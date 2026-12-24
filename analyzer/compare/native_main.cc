// Part of Flowtract (Apache License 2.0, see /LICENSE).
//
// COMPARISON BUILDS ONLY: a command-line driver around the entry points of ../bridge/bridge.cc, compiled natively
// together with the UNPATCHED official source (build_native.sh). It gives saved request bytes to ft_analyze and
// writes the answers in the layout compare_answers.py reads, so that the module and a native build of the same
// official source can be compared byte by byte.
//
//   usage: ft_bridge_native [--tables | --scripts] <dir with *.request.pb> <out dir>
//              --tables: ft_extract_table_names, --scripts: ft_parse_script
//          ft_bridge_native --identity
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

extern "C" {
void* ft_identity();
void* ft_analyze(const void* request_bytes, uint32_t request_size);
void* ft_extract_table_names(const void* request_bytes, uint32_t request_size);
void* ft_parse_script(const void* request_bytes, uint32_t request_size);
}

namespace {
struct Answer {
  uint32_t status;
  std::string payload;
};
Answer Take(void* buffer) {
  auto* b = static_cast<const uint8_t*>(buffer);
  const uint32_t size = b[0] | (b[1] << 8) | (b[2] << 16) | (uint32_t{b[3]} << 24);
  Answer a{b[4], std::string(reinterpret_cast<const char*>(b + 5), size - 1)};
  free(buffer);
  return a;
}
}  // namespace

int main(int argc, char** argv) {
  namespace fs = std::filesystem;
  if (argc == 2 && std::string(argv[1]) == "--identity") {
    std::cout << Take(ft_identity()).payload;
    return 0;
  }
  auto* entry = ft_analyze;
  if (argc == 4 && (std::string(argv[1]) == "--tables" || std::string(argv[1]) == "--scripts")) {
    entry = std::string(argv[1]) == "--tables" ? ft_extract_table_names : ft_parse_script;
    ++argv;
    --argc;
  }
  if (argc != 3) {
    std::cerr << "usage: ft_bridge_native [--tables | --scripts] <requests dir> <out dir> | --identity\n";
    return 2;
  }
  std::vector<fs::path> files;
  for (const auto& e : fs::directory_iterator(argv[1])) {
    if (e.path().string().ends_with(".request.pb")) files.push_back(e.path());
  }
  std::sort(files.begin(), files.end());
  fs::create_directories(argv[2]);
  int count[4] = {0, 0, 0, 0};
  for (const auto& f : files) {
    std::ifstream in(f, std::ios::binary);
    std::stringstream ss;
    ss << in.rdbuf();
    const std::string req = ss.str();
    const Answer a = Take(entry(req.data(), static_cast<uint32_t>(req.size())));
    std::string name = f.filename().string();
    name = name.substr(0, name.size() - std::string(".request.pb").size());
    static const char* const ext[4] = {".response.pb", ".rejected.txt", ".invalid.txt", ".failure.txt"};
    std::ofstream out(fs::path(argv[2]) / (name + ext[a.status < 4 ? a.status : 3]), std::ios::binary);
    out.write(a.payload.data(), static_cast<std::streamsize>(a.payload.size()));
    count[a.status < 4 ? a.status : 3]++;
  }
  std::cout << "requests=" << files.size() << " accepted=" << count[0] << " rejected=" << count[1]
            << " invalid_request=" << count[2] << " analyzer_failure=" << count[3] << "\n";
  return 0;
}
