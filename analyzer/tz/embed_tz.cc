// Part of Flowtract (Apache License 2.0, see /LICENSE).
//
// Build tool (runs on the build host, is not part of the module): reads a directory written by zic and prints one
// C++ fragment with every zoneinfo file as data.
//
//   usage: embed_tz <zoneinfo directory> <tzdata version>
//
// Output (included by ../bridge/tz_embedded.cc):
//   kTzVersion          the release name given on the command line
//   kTzContentSha256    SHA-256, lower-case hex, over the canonical listing defined below
//   kTzZoneCount        number of zone names
//   kTzBlob             the distinct file contents, concatenated in order of first use
//   kTzEntries          {name, offset, size} sorted by the bytes of the name (so that a binary search finds it)
//
// Canonical listing (what the hash identifies: which name has which TZif bytes, independent of the layout of the
// blob): for every zone in byte order of its name:  name, one 0x00 byte, the size as 8 bytes little endian, the
// file content.
//
// The output depends only on the names and the bytes of the files: no time, no path, no host property.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <string>
#include <vector>

namespace {

class Sha256 {
 public:
  void Update(const unsigned char* p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
      buf_[len_++] = p[i];
      if (len_ == 64) {
        Block();
        len_ = 0;
      }
    }
    total_ += n;
  }
  void Update(const std::string& s) { Update(reinterpret_cast<const unsigned char*>(s.data()), s.size()); }
  std::string Hex() {
    const uint64_t bits = total_ * 8;
    const unsigned char one = 0x80, zero = 0;
    Update(&one, 1);
    while (len_ != 56) Update(&zero, 1);
    unsigned char be[8];
    for (int i = 0; i < 8; ++i) be[i] = static_cast<unsigned char>(bits >> (56 - 8 * i));
    Update(be, 8);
    static const char* d = "0123456789abcdef";
    std::string out;
    for (uint32_t h : h_) {
      for (int s = 28; s >= 0; s -= 4) out.push_back(d[(h >> s) & 15]);
    }
    return out;
  }

 private:
  static uint32_t R(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
  void Block() {
    static const uint32_t k[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
      w[i] = (uint32_t{buf_[4 * i]} << 24) | (uint32_t{buf_[4 * i + 1]} << 16) | (uint32_t{buf_[4 * i + 2]} << 8) |
             uint32_t{buf_[4 * i + 3]};
    }
    for (int i = 16; i < 64; ++i) {
      const uint32_t s0 = R(w[i - 15], 7) ^ R(w[i - 15], 18) ^ (w[i - 15] >> 3);
      const uint32_t s1 = R(w[i - 2], 17) ^ R(w[i - 2], 19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h_[0], b = h_[1], c = h_[2], d = h_[3], e = h_[4], f = h_[5], g = h_[6], h = h_[7];
    for (int i = 0; i < 64; ++i) {
      const uint32_t t1 = h + (R(e, 6) ^ R(e, 11) ^ R(e, 25)) + ((e & f) ^ (~e & g)) + k[i] + w[i];
      const uint32_t t2 = (R(a, 2) ^ R(a, 13) ^ R(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
      h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h_[0] += a; h_[1] += b; h_[2] += c; h_[3] += d; h_[4] += e; h_[5] += f; h_[6] += g; h_[7] += h;
  }
  uint32_t h_[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  unsigned char buf_[64];
  size_t len_ = 0;
  uint64_t total_ = 0;
};

bool PlainName(const std::string& s) {
  if (s.empty()) return false;
  for (unsigned char c : s) {
    const bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '/' ||
                    c == '_' || c == '-' || c == '+' || c == '.';
    if (!ok) return false;
  }
  return true;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "usage: embed_tz <zoneinfo directory> <tzdata version>\n";
    return 2;
  }
  namespace fs = std::filesystem;
  const fs::path root(argv[1]);
  const std::string version(argv[2]);
  if (!PlainName(version)) {
    std::cerr << "embed_tz: unexpected version text\n";
    return 1;
  }
  std::map<std::string, std::string> zones;  // name -> content; std::map orders std::string by its bytes
  for (const auto& e : fs::recursive_directory_iterator(root)) {
    if (e.is_directory()) continue;
    const std::string name = fs::relative(e.path(), root).generic_string();
    std::ifstream in(e.path(), std::ios::binary);
    std::string content((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    if (!in.good() && !in.eof()) {
      std::cerr << "embed_tz: cannot read " << name << "\n";
      return 1;
    }
    if (!PlainName(name) || content.size() < 44 || content.compare(0, 4, "TZif") != 0) {
      std::cerr << "embed_tz: not a zoneinfo file: " << name << "\n";
      return 1;
    }
    zones[name] = std::move(content);
  }
  if (zones.size() < 300) {
    std::cerr << "embed_tz: only " << zones.size() << " zones found\n";
    return 1;
  }

  Sha256 hash;
  std::string blob;
  std::map<std::string, size_t> offset_of;  // content -> offset in the blob
  struct Entry {
    std::string name;
    size_t offset, size;
  };
  std::vector<Entry> entries;
  for (const auto& [name, content] : zones) {
    hash.Update(name);
    unsigned char sep_and_size[9] = {0};
    for (int i = 0; i < 8; ++i) sep_and_size[1 + i] = static_cast<unsigned char>(uint64_t{content.size()} >> (8 * i));
    hash.Update(sep_and_size, 9);
    hash.Update(content);
    auto it = offset_of.find(content);
    if (it == offset_of.end()) {
      it = offset_of.emplace(content, blob.size()).first;
      blob += content;
    }
    entries.push_back({name, it->second, content.size()});
  }

  std::printf("// GENERATED by embed_tz from the zoneinfo files of tzdata %s. Do not edit.\n", version.c_str());
  std::printf("static const char kTzVersion[] = \"%s\";\n", version.c_str());
  std::printf("static const char kTzContentSha256[] = \"%s\";\n", hash.Hex().c_str());
  std::printf("static const unsigned kTzZoneCount = %zu;\n", entries.size());
  std::printf("static const unsigned kTzDistinctContents = %zu;\n", offset_of.size());
  std::printf("static const unsigned char kTzBlob[%zu] = {", blob.size());
  for (size_t i = 0; i < blob.size(); ++i) {
    if (i % 24 == 0) std::printf("\n");
    std::printf("%u,", static_cast<unsigned>(static_cast<unsigned char>(blob[i])));
  }
  std::printf("\n};\n");
  std::printf("struct TzEntry { const char* name; unsigned offset; unsigned size; };\n");
  std::printf("static const TzEntry kTzEntries[%zu] = {\n", entries.size());
  for (const Entry& e : entries) std::printf("{\"%s\",%zu,%zu},\n", e.name.c_str(), e.offset, e.size);
  std::printf("};\n");
  return 0;
}
