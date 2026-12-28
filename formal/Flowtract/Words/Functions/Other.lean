import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Other — words for the functions that belong to no other family -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase fnDistinct (b : Bool) : "NULL も 1 つの値とみなす比較（IS DISTINCT FROM、NOT の付いた形は真：{b}）" := OtherFn.distinct b
reading_noun fnIpNetMask : "ネットワークの部分を示すバイト列（NET.IP_NET_MASK）" := OtherFn.ipNetMask
reading_noun fnIpTrunc : "住所の、ネットワークの部分だけを残したバイト列（NET.IP_TRUNC）" := OtherFn.ipTrunc
reading_noun fnIpv4FromInt : "整数から IPv4 の住所への変換（NET.IPV4_FROM_INT64）" := OtherFn.ipv4FromInt
reading_noun fnIpv4ToInt : "IPv4 の住所から整数への変換（NET.IPV4_TO_INT64）" := OtherFn.ipv4ToInt
reading_noun fnPi : "円周率に最も近い FLOAT64 の値（PI）" := OtherFn.pi
reading_noun fnAllDistinct : "配列に同じ要素が 2 つ以上無いこと（ARRAY_IS_DISTINCT）" := OtherFn.allDistinct
reading_noun fnGroupKey : "値の入る組を表す文字列を求める関数" note "GROUP BY のキーのために、読み取りが付け加える。SQL には書けない。" := OtherFn.groupKey
reading_noun fnSigned : "値を、そのままか、中の FLOAT64 の -0 をどれも 0 にして返す関数" note "2 つ目の引数が 0 なら -0 を 0 にし、-0 ならそのまま返す。TO_JSON_STRING の引数のために、読み取りが付け加える。SQL には書けない。" := OtherFn.signed
reading_phrase fnRaised (i : Nat) : "必ずエラーになる呼び出し（ERROR）を、番号 {i} の型の場所に置くための変換" := OtherFn.raised i
reading_noun fnRaise : "必ずエラーになる関数（ERROR）" := OtherFact.raise
reading_noun fnSessionUser : "実行した利用者（SESSION_USER）" := OtherFact.sessionUser
reading_noun fnNetHost : "URL のホスト名（NET.HOST）" := OtherFact.host
reading_noun fnNetPublicSuffix : "URL の公開された末尾の名前（NET.PUBLIC_SUFFIX）" := OtherFact.publicSuffix
reading_noun fnNetRegDomain : "URL の登録された名前（NET.REG_DOMAIN）" := OtherFact.regDomain
reading_noun fnIpFromString : "文字列から IP の住所への変換（NET.IP_FROM_STRING）" := OtherFact.ipFromString
reading_noun fnSafeIpFromString : "文字列から IP の住所への、エラーにならない変換（NET.SAFE_IP_FROM_STRING）" := OtherFact.safeIpFromString
reading_noun fnIpToString : "IP の住所から文字列への変換（NET.IP_TO_STRING）" := OtherFact.ipToString
reading_noun fnZstdCompress : "圧縮したバイト列（ZSTD_COMPRESS）" := OtherFact.compress
reading_noun fnZstdToBytes : "圧縮を解いたバイト列（ZSTD_DECOMPRESS_TO_BYTES）" := OtherFact.decompressToBytes
reading_noun fnMlDistance : "2 つのベクトルの距離（ML.DISTANCE）" := OtherFact.mlDistance
reading_noun fnZstdToString : "圧縮を解いた文字列（ZSTD_DECOMPRESS_TO_STRING）" := OtherFact.decompressToString

end Flowtract.Words
