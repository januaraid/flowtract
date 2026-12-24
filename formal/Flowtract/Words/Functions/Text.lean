import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Text — words for the functions of `Core.Lib.Text` and `Core.Builtin.Text` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnStartsWith : "前方一致（STARTS_WITH）" := TextFn.startsWith
reading_noun fnEndsWith : "後方一致（ENDS_WITH）" := TextFn.endsWith
reading_noun fnByteLength : "バイト数（BYTE_LENGTH）" := TextFn.byteLength
reading_noun fnCharLength : "文字数（CHAR_LENGTH）" := TextFn.charLength
reading_noun fnSubstr : "部分の取り出し（SUBSTR）" := TextFn.substr
reading_noun fnLeft : "先頭の部分（LEFT）" := TextFn.left
reading_noun fnRight : "末尾の部分（RIGHT）" := TextFn.right
reading_noun fnLpad : "左詰めの補い（LPAD）" := TextFn.lpad
reading_noun fnRpad : "右詰めの補い（RPAD）" := TextFn.rpad
reading_noun fnTrim : "両端の除去（TRIM）" := TextFn.trim
reading_noun fnLtrim : "先頭の除去（LTRIM）" := TextFn.ltrim
reading_noun fnRtrim : "末尾の除去（RTRIM）" := TextFn.rtrim
reading_noun fnReplace : "置き換え（REPLACE）" := TextFn.replace
reading_noun fnSplit : "区切りでの分割（SPLIT）" := TextFn.split
reading_noun fnStrpos : "最初に現れる位置（STRPOS）" := TextFn.strpos
reading_noun fnReverse : "並びの反転（REVERSE）" := TextFn.reverse
reading_noun fnRepeated : "繰り返し（REPEAT）" := TextFn.repeated
reading_noun fnTranslate : "文字ごとの置き換え（TRANSLATE）" := TextFn.translate
reading_noun fnEditDistance : "編集距離（EDIT_DISTANCE）" := TextFn.editDistance
reading_noun fnToHex : "16進数への変換（TO_HEX）" := TextFn.toHex
reading_noun fnFromHex : "16進数からの変換（FROM_HEX）" := TextFn.fromHex
reading_noun fnToBase64 : "Base64への変換（TO_BASE64）" := TextFn.toBase64
reading_noun fnToBase32 : "Base32への変換（TO_BASE32）" := TextFn.toBase32
reading_noun fnUnicode : "最初の文字の番号（UNICODE）" := TextFn.unicode
reading_noun fnToCodePoints : "文字の番号の配列（TO_CODE_POINTS）" := TextFn.toCodePoints
reading_noun fnCodePointsToBytes : "番号の配列からのバイト列（CODE_POINTS_TO_BYTES）" := TextFn.codePointsToBytes
reading_noun fnLike : "パターンとの一致（LIKE）" := TextFn.like
reading_noun fnLikeAny : "どれかのパターンとの一致（LIKE ANY）" := TextFn.likeAny
reading_noun fnLikeAll : "すべてのパターンとの一致（LIKE ALL）" := TextFn.likeAll
reading_noun fnNotLikeAny : "どれかのパターンとの不一致（NOT LIKE ANY）" := TextFn.notLikeAny
reading_noun fnNotLikeAll : "すべてのパターンとの不一致（NOT LIKE ALL）" := TextFn.notLikeAll

reading_noun fnUpper : "大文字への変換（UPPER）" := TextFact.upper
reading_noun fnLower : "小文字への変換（LOWER）" := TextFact.lower
reading_noun fnInitcap : "語の先頭だけの大文字化（INITCAP）" := TextFact.initcap
reading_noun fnSoundex : "発音の符号（SOUNDEX）" := TextFact.soundex
reading_noun fnAscii : "最初の文字のASCIIの番号（ASCII）" := TextFact.ascii
reading_noun fnChr : "番号の表す文字（CHR）" := TextFact.chr
reading_noun fnCodePointsToString : "番号の配列からの文字列（CODE_POINTS_TO_STRING）" := TextFact.codePointsToString
reading_noun fnInstr : "何番目かに現れる位置（INSTR）" := TextFact.instr
reading_noun fnSafeConvertBytesToString : "バイト列の文字列への変換（SAFE_CONVERT_BYTES_TO_STRING）" := TextFact.safeConvertBytesToString
reading_noun fnFromBase64 : "Base64からの変換（FROM_BASE64）" := TextFact.fromBase64
reading_noun fnFromBase32 : "Base32からの変換（FROM_BASE32）" := TextFact.fromBase32
reading_noun fnFormat : "書式による文字列（FORMAT）" := TextFact.format
reading_noun fnMd5 : "ハッシュ値（MD5）" := TextFact.md5
reading_noun fnSha1 : "ハッシュ値（SHA1）" := TextFact.sha1
reading_noun fnSha256 : "ハッシュ値（SHA256）" := TextFact.sha256
reading_noun fnSha512 : "ハッシュ値（SHA512）" := TextFact.sha512
reading_noun fnFarmFingerprint : "整数のハッシュ値（FARM_FINGERPRINT）" := TextFact.farmFingerprint
reading_noun fnLikeAnyArray : "配列のどれかのパターンとの一致（LIKE ANY UNNEST）" := TextFact.likeAnyArray
reading_noun fnLikeAllArray : "配列のすべてのパターンとの一致（LIKE ALL UNNEST）" := TextFact.likeAllArray
reading_noun fnNotLikeAnyArray : "配列のどれかのパターンとの不一致（NOT LIKE ANY UNNEST）" := TextFact.notLikeAnyArray
reading_noun fnNotLikeAllArray : "配列のすべてのパターンとの不一致（NOT LIKE ALL UNNEST）" := TextFact.notLikeAllArray
reading_noun fnRegexpContains : "正規表現に合う部分の有無（REGEXP_CONTAINS）" := TextFact.regexpContains
reading_noun fnRegexpExtract : "正規表現に合う部分（REGEXP_EXTRACT）" := TextFact.regexpExtract
reading_noun fnRegexpExtractAll : "正規表現に合う部分のすべて（REGEXP_EXTRACT_ALL）" := TextFact.regexpExtractAll
reading_noun fnRegexpInstr : "正規表現に合う位置（REGEXP_INSTR）" := TextFact.regexpInstr
reading_noun fnRegexpReplace : "正規表現に合う部分の置き換え（REGEXP_REPLACE）" := TextFact.regexpReplace

reading_noun formNfc : "NFC の形" := NormalForm.nfc
reading_noun formNfkc : "NFKC の形" := NormalForm.nfkc
reading_noun formNfd : "NFD の形" := NormalForm.nfd
reading_noun formNfkd : "NFKD の形" := NormalForm.nfkd
reading_phrase fnNormalize (f : NormalForm) : "{f}への正規化（NORMALIZE）" := TextFact.normalize f
reading_phrase fnNormalizeAndCasefold (f : NormalForm) : "{f}への、大文字と小文字の違いを除いた正規化（NORMALIZE_AND_CASEFOLD）" := TextFact.normalizeAndCasefold f

end Flowtract.Words
