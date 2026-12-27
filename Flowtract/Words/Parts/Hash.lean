import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Parts.Hash — words for the hash functions (`Core.Lib.Hash`) and for keys made with them -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun famHashFn : "ハッシュ関数" := HashFn
reading_phrase famLibHash (f : HashFn) : "ハッシュの{f}" := LibFn.hash f
reading_noun fnMd5 : "ハッシュ値（MD5）" := HashFn.md5
reading_noun fnSha1 : "ハッシュ値（SHA1）" := HashFn.sha1
reading_noun fnSha256 : "ハッシュ値（SHA256）" := HashFn.sha256
reading_noun fnSha512 : "ハッシュ値（SHA512）" := HashFn.sha512
reading_noun fnFarmFingerprint : "整数のハッシュ値（FARM_FINGERPRINT）" := HashFn.farmFingerprint

reading_phrase haRule (f : HashFn) : "{f}の、名前、型、計算" := f.rule
reading_phrase haRuleBytes (text : String) (hash : List UInt8 → List UInt8) : "SQL での名前{text}の、BYTES を返すハッシュ関数の、名前、型、計算（ハッシュ：{hash}）" := HashFn.rule.bytes text hash
reading_phrase haBytesOn (hash : List UInt8 → List UInt8) (ds : List Datum) : "NULL でない引数{ds}のバイトの並びに、{hash}を適用した結果"
  note "STRING は UTF-8 で表す。" := HashFn.bytesOn hash ds
reading_phrase haBytesOnFn (hash : List UInt8 → List UInt8) : "NULL でない引数のバイトの並びに、{hash}を適用する計算" := HashFn.bytesOn hash
reading_phrase haFarmOn (ds : List Datum) : "NULL でない引数{ds}での FARM_FINGERPRINT の結果" note "STRING は UTF-8 で表す。" := HashFn.farmOn ds
reading_phrase haFarmOnFn : "NULL でない引数での FARM_FINGERPRINT の計算" := HashFn.farmOn

/-! ## The values -/

reading_phrase haMd5 (s : List UInt8) : "{s}の MD5（16 バイト）" := Hash.md5 s
reading_phrase haMd5Fn : "MD5" := Hash.md5
reading_phrase haSha1 (s : List UInt8) : "{s}の SHA-1（20 バイト）" := Hash.sha1 s
reading_phrase haSha1Fn : "SHA-1" := Hash.sha1
reading_phrase haSha256 (s : List UInt8) : "{s}の SHA-256（32 バイト）" := Hash.sha256 s
reading_phrase haSha256Fn : "SHA-256" := Hash.sha256
reading_phrase haSha512 (s : List UInt8) : "{s}の SHA-512（64 バイト）" := Hash.sha512 s
reading_phrase haSha512Fn : "SHA-512" := Hash.sha512
reading_phrase haFarm (s : List UInt8) : "{s}の FARM_FINGERPRINT（整数）" := Hash.farmFingerprint s
reading_phrase haFarmFn : "FARM_FINGERPRINT" := Hash.farmFingerprint
reading_phrase haFingerprint64 (s : List UInt8) : "{s}の、FarmHash の Fingerprint64（64 ビットの語）" := Hash.fingerprint64 s

/-! ## Keys -/

reading_phrase haNoCollision {α : Type} (hash : List UInt8 → α) (texts : List (List UInt8)) : "{texts}の中では、{hash}の値が衝突しない"
  note "値の同じ 2 つは、もとも同じである。並びに無いものについては、何も述べない。" := Hash.NoCollision hash texts
reading_phrase haTextAt (column : Nat) (row : Row) : "{row}の番号{column}（先頭が 0）の列の値が、ハッシュ関数に渡すバイトの並び"
  note "STRING では UTF-8 で表したもの。NULL と、ほかの型の値では、値なし。" := Hash.textAt column row
reading_phrase haTextAtFn (column : Nat) : "行の番号{column}（先頭が 0）の列の値が、ハッシュ関数に渡すバイトの並び" := Hash.textAt column

/-! ## How they are computed -/

reading_phrase haNow {α : Type} (n : Nat) (k : Nat → α) : "数{n}に{k}を適用した結果" note "計算の順序だけを指定するもので、値には関わらない。" := Hash.now n k
reading_phrase haAdd (w a b : Nat) : "{w}ビットの語{a}と{b}の和" note "2 の、ビット数の乗を法とする。" := Hash.add w a b
reading_phrase haRotl (w n a : Nat) : "{w}ビットの語{a}を{n}ビットだけ左に回転したもの" := Hash.rotl w n a
reading_phrase haRotr (w n a : Nat) : "{w}ビットの語{a}を{n}ビットだけ右に回転したもの" := Hash.rotr w n a
reading_phrase haFlip (w a : Nat) : "{w}ビットの語{a}の全ビットを反転したもの" := Hash.flip w a
reading_phrase haOfBig (s : List UInt8) : "{s}をビッグエンディアンで読んだ数" := Hash.ofBig s
reading_phrase haOfLittle (s : List UInt8) : "{s}をリトルエンディアンで読んだ数" := Hash.ofLittle s
reading_phrase haToBig (n a : Nat) : "数{a}の下の{n}バイトを、ビッグエンディアンで並べたもの" := Hash.toBig n a
reading_phrase haToLittle (n a : Nat) : "数{a}の下の{n}バイトを、リトルエンディアンで並べたもの" := Hash.toLittle n a
reading_phrase haPieces {α : Type} (n count : Nat) (s : List α) : "{s}を先頭から{n}個ずつに、{count}回分けたもの" := Hash.pieces n count s
reading_phrase haPadded (block : Nat) (len message : List UInt8) : "{message}に、0x80 のバイト、0 のバイト、長さ{len}を足して、{block}バイトの倍数にしたもの"
  note "0 のバイトは、最も少なく足す。" := Hash.padded block len message
reading_phrase haWritten (count : Nat) (write : Nat → List UInt8) (ws : List Nat) : "語{ws}の先頭の{count}個を、{write}でバイトに直して並べたもの" := Hash.written count write ws
reading_phrase haSchedule (next : List Nat → Nat) (count : Nat) (ws : List Nat) : "語{ws}を、{count}個だけ延ばしたもの（次の語の決め方：{next}）" := Hash.schedule next count ws
reading_phrase haMd5Block (h : List Nat) (b : List UInt8) : "MD5 の状態{h}に、ブロック{b}を混ぜた次の状態" := Hash.md5Block h b
reading_phrase haSha1Block (h : List Nat) (b : List UInt8) : "SHA-1 の状態{h}に、ブロック{b}を混ぜた次の状態" := Hash.sha1Block h b
reading_noun haSha2 : "SHA-256 と SHA-512 の規則（語の大きさと定数）" := Hash.Sha2
reading_noun haSha256Rule : "SHA-256 の規則" := Hash.sha256Rule
reading_noun haSha512Rule : "SHA-512 の規則" := Hash.sha512Rule
reading_phrase haSha2Digest (p : Hash.Sha2) (s : List UInt8) : "{p}による{s}のハッシュ値" := p.digest s
reading_phrase haSha2Block (p : Hash.Sha2) (h : List Nat) (b : List UInt8) : "{p}で、状態{h}にブロック{b}を混ぜた次の状態" := p.block h b

end Flowtract.Words
