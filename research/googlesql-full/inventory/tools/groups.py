"""The feature groups of the inventory and the rules that put every documented function and every section of the reference into a group.
A function or a section no rule covers is an error (build_inventory.py), so nothing of the official lists is dropped silently."""
import re
G={}
def _g(s):
    for l in s.strip().split('\n'):
        i,n=l.split('|',1); G[i]=n
_g("""T01|BOOL・INT64 の値
T02|STRING の値（等値・順序）
T03|BYTES の値
T04|NUMERIC・BIGNUMERIC
T05|FLOAT64
T06|DATE
T07|DATETIME・TIME
T08|TIMESTAMP とタイムゾーン
T09|INTERVAL
T10|RANGE
T11|ARRAY の値
T12|STRUCT の値
T13|JSON の値
T14|GEOGRAPHY の値
T15|GRAPH_ELEMENT・GRAPH_PATH
T16|MEASURE
T17|型変換（CAST・暗黙変換・上位型・パラメータ化型）
T18|照合順序（collation）
E01|比較・論理・IN・BETWEEN・IS
E02|整数と10進数の算術
E03|条件式（CASE・IF・COALESCE・IFNULL・NULLIF）
E04|SAFE. 接頭辞と SAFE_ 算術
E05|LIKE・量化 LIKE
E06|添字・フィールドアクセス
E07|ビット演算
F01|文字列の基本関数
F02|Unicode の表に依る文字列関数（大小変換・正規化）
F03|正規表現（RE2）
F04|厳密に定まる数学関数（丸め・剰余・最大最小など）
F05|浮動小数点の超越関数
F06|日付・日時の算術（暦）
F07|TIMESTAMP の算術とタイムゾーンの変換
F08|書式と構文解析（FORMAT・PARSE_*）
F09|INTERVAL・RANGE の関数
F10|配列の関数
F11|JSON の関数
F12|ハッシュと符号化
F13|NET 関数
F14|GEOGRAPHY の関数
F15|現在時刻の関数
F16|乱数・UUID
F17|暗号・鍵・DLP・FPE
F18|圧縮
F19|検索・ベクトル・テキスト分析
F20|ML・AI の関数と文
F21|外部オブジェクト・連携クエリの関数
F22|利用者・セッションの関数
F23|ERROR・TYPEOF
F24|変更履歴（APPENDS・CHANGES）と GAP_FILL
F25|スケッチ（HLL・KLL）
A01|順序に依らない厳密な集約
A02|順序や選び方に依る集約（ARRAY_AGG・STRING_AGG・ANY_VALUE・MAX_BY）
A03|浮動小数点の集約（AVG・統計）
A04|近似集約
A05|差分プライバシー・AGGREGATION_THRESHOLD
A06|GROUPING SETS・ROLLUP・CUBE
W01|番号付け・ナビゲーションのウィンドウ関数
W02|フレームつきの集約ウィンドウ
W03|QUALIFY
W04|PERCENTILE_CONT・PERCENTILE_DISC
Q01|1 テーブルの SELECT・WHERE
Q02|SELECT * と EXCEPT・REPLACE
Q03|WITH・FROM の副問い合わせ
Q04|INNER JOIN・CROSS JOIN
Q05|LEFT・RIGHT・FULL JOIN
Q06|集合演算（UNION・INTERSECT・EXCEPT）
Q07|GROUP BY・HAVING
Q08|DISTINCT
Q09|相関の無い式の副問い合わせ
Q10|相関副問い合わせ・EXISTS
Q11|UNNEST（相関する配列の結合）
Q12|ORDER BY
Q13|PIVOT・UNPIVOT
Q14|再帰 CTE
Q15|TABLESAMPLE
Q16|MATCH_RECOGNIZE
Q17|グラフ問い合わせ（GQL・GRAPH_TABLE）
Q18|パイプ構文
Q19|ワイルドカードテーブル・擬似列
Q20|FOR SYSTEM_TIME AS OF
Q21|INFORMATION_SCHEMA
Q22|クエリパラメータ・システム変数
Q23|値テーブル（SELECT AS STRUCT・AS VALUE）
Q24|LIMIT・OFFSET
U01|テーブルの全件更新（CTAS）
U02|論理ビュー
U03|マテリアライズドビュー
U04|増分更新: 追記
U05|増分更新: キーによる MERGE
U06|増分更新: パーティションの置き換え（insert_overwrite）
U07|増分更新: microbatch・delete+insert・述語つき MERGE
U08|ephemeral（SQL への埋め込み）
U09|snapshot（SCD2）
U10|前後の処理（hooks・pre/post operations）
U11|任意の DML（INSERT・UPDATE・DELETE・MERGE・TRUNCATE）
U12|スキーマの作成と変更（DDL・既定値・on_schema_change）
U13|パーティション・クラスタリング・制約の宣言
U14|外部テーブル・Iceberg
U15|Python モデル・実行時に作られる SQL（JiT）
H01|SQL UDF・SQL UDAF
H02|JavaScript・Python の UDF・UDAF
H03|リモート関数
H04|テーブル関数（TVF）
H05|ストアドプロシージャ（SQL）
H06|スクリプト（手続き言語）
H07|動的 SQL（EXECUTE IMMEDIATE）
H08|トランザクション
H09|Spark のプロシージャ
H10|権限・予約・索引・読み込み・書き出しなどの管理
H11|行アクセスポリシー・データポリシー""")
FAMILY={'aead_encryption_functions':'F17','dlp_functions':'F17','fpe_functions':'F17','aggregate-dp-functions':'A05','text-analysis-functions':'F19',
 'bit_functions':'E07','json_functions':'F11','conversion_functions':'T17','statistical_aggregate_functions':'A03','numbering_functions':'W01',
 'navigation_functions':'W01','date_functions':'F06','datetime_functions':'F06','time_functions':'F06','timestamp_functions':'F07','graph-sql-functions':'Q17','graph-gql-functions':'Q17',
 'debugging_functions':'F23','table-functions-built-in':'F21','federated_query_functions':'F21','hash_functions':'F12','range-functions':'F09','interval_functions':'F09',
 'hll_functions':'F25','kll_functions':'F25','net_functions':'F13','objectref_functions':'F21','geography_functions':'F14','search_functions':'F19','security_functions':'F22',
 'vectorindex_functions':'F19','compression-functions':'F18','approximate_aggregate_functions':'A04','array_functions':'F10','string_functions':'F01'}
NAME={}
for g,ns in {
 'F05':'ACOS ACOSH ASIN ASINH ATAN ATAN2 ATANH CBRT COS COSH COSINE_DISTANCE COT COTH CSC CSCH EUCLIDEAN_DISTANCE EXP LN LOG LOG10 POW POWER SEC SECH SIN SINH SQRT TAN TANH',
 'F04':'ABS CEIL CEILING DIV FLOOR GREATEST LEAST MOD RANGE_BUCKET ROUND SIGN TRUNC IEEE_DIVIDE IS_INF IS_NAN','F16':'RAND GENERATE_UUID','F23':'TYPEOF ERROR',
 'E04':'SAFE_ADD SAFE_DIVIDE SAFE_MULTIPLY SAFE_NEGATE SAFE_SUBTRACT',
 'A01':'COUNT COUNTIF LOGICAL_AND LOGICAL_OR MAX MIN SUM BIT_AND BIT_OR BIT_XOR','A02':'ANY_VALUE ARRAY_AGG ARRAY_CONCAT_AGG STRING_AGG MAX_BY MIN_BY','A03':'AVG','A06':'GROUPING','T16':'AGG',
 'F24':'APPENDS CHANGES GAP_FILL','F06':'DATE_BUCKET DATETIME_BUCKET','F07':'TIMESTAMP_BUCKET EXTRACT',
 'F02':'LOWER UPPER INITCAP NORMALIZE NORMALIZE_AND_CASEFOLD','F19':'CONTAINS_SUBSTR','T18':'COLLATE',
 'F03':'REGEXP_CONTAINS REGEXP_EXTRACT REGEXP_EXTRACT_GROUPS REGEXP_EXTRACT_ALL REGEXP_INSTR REGEXP_REPLACE REGEXP_SUBSTR',
 'F08':'FORMAT FORMAT_DATE PARSE_DATE FORMAT_DATETIME PARSE_DATETIME FORMAT_TIME PARSE_TIME FORMAT_TIMESTAMP PARSE_TIMESTAMP',
 'F12':'FROM_BASE32 FROM_BASE64 FROM_HEX TO_BASE32 TO_BASE64 TO_HEX','W04':'PERCENTILE_CONT PERCENTILE_DISC',
 'F15':'CURRENT_DATE CURRENT_DATETIME CURRENT_TIME CURRENT_TIMESTAMP','E03':'IF IFNULL COALESCE NULLIF'}.items():
    for n in ns.split(): NAME[n]=g
def function_group(name,family):
    if 'ifferential' in name or 'IFFERENTIAL' in name: return 'A05'
    return NAME.get(re.sub(r'\s*\(.*','',name)) or FAMILY.get(family)
# Sections of the other pages: (page regex, title regex, group or '-' for explanation, arguments, permissions, how-to). First match wins.
SEC=[(r'.*',r'^(Console|bq|API|Java|Node\.js|Python|Syntax|Arguments|Details|Required permissions|IAM roles|Examples?|Example|SQL examples|.*option_list|.*options_list|Function list|Language list|.* list|Best practices|Run DDL statements|On-demand query size calculation|SQL syntax.*|Permissions required|Sample tables|Common tables used in examples|See also|Limitations|(Inventory|NewArrivals|Warehouse|DetailedInventory) table|Tables used in examples|Tables for examples|user_list|column|Non-partitioned tables|OPTIONS)$','-')]
def _s(p,rules):
    for l in rules.strip().split('\n'):
        t,g=l.rsplit('=>',1); SEC.append((p,t.strip(),g.strip()))
_s('query-syntax',r"""^SELECT \*( EXCEPT| REPLACE)?$|expression\.\* => Q02
SELECT DISTINCT => Q08
AS STRUCT|AS VALUE|[Vv]alue table => Q23
^PIVOT|^UNPIVOT => Q13
TABLESAMPLE => Q15
MATCH_RECOGNIZE|^(PARTITION BY|MEASURES|PATTERN|DEFINE) clause|Match disamb => Q16
GRAPH_TABLE => Q17
UNNEST|Correlated join => Q11
\[INNER\]|CROSS JOIN|Comma cross => Q04
FULL|LEFT|RIGHT => Q05
[Jj]oin => Q04
GROUPING SETS|ROLLUP|CUBE => A06
^GROUP BY|^Group rows|HAVING|Mandatory agg => Q07
^ORDER BY => Q12
LIMIT => Q24
QUALIFY => W03
WINDOW clause => W02
^Set operators|^UNION|^INTERSECT|^EXCEPT => Q06
RECURSIVE|Recursive => Q14
WITH clause|CTE => Q03
AGGREGATION_THRESHOLD|[Dd]ifferential|Privacy param => A05
Table function => H04
[Aa]lias|Range variables|SELECT|WHERE|FROM|Appendix => Q01""")
_s('pipe-syntax','^.*$ => Q18')
_s('data-types',r"""^Array|array => T11
^Boolean|Integer type => T01
[Bb]ytes => T03
^Date type|^Canonical format => T06
^Datetime|^Time type => T07
^Geography => T14
^Graph => T15
^Interval|interval => T09
^JSON => T13
^Measure => T16
^Decimal|^Numeric => T04
^Floating => T05
^Range|range => T10
Additional details => T10
[Ss]truct => T12
^String|string => T02
^Timestamp|Time zones => T08
Parameterized data types => T17
Collatable => T18
Data type|data types => -""")
_s('lexical',r"""NUMERIC lit => T04
Integer => T01
Floating => T05
String and bytes => T02
Array => T11
Struct => T12
^Date lit => T06
Time lit|Datetime => T07
Timestamp => T08
Range => T10
Interval => T09
JSON => T13
[Qq]uery parameters => Q22
. => Q01""")
_s('conversion_rules','. => T17'); _s('collation-concepts','. => T18'); _s('format-elements','. => F08'); _s('conditional_expressions','. => E03'); _s('text-analysis','. => F19')
_s('functions-reference',r"""SAFE => E04
user-defined => H01
. => -""")
_s('aggregate-function-calls',r"""HAVING M|maximum => A02
Multi-level|multi-level => A01
. => A01""")
_s('window-function-calls',r"""QUALIFY => W03
[Rr]ank|most popular|last value => W01
. => W02"""); _s('window-functions','. => W01')
_s('operators',r"""[Gg]raph|DIFFERENT|DESTINATION|SOURCE|SAME => Q17
Field access|subscript => E06
Date arith|Datetime sub => F06
Interval => F09
Arithmetic => E02
Bitwise => E07
EXISTS => Q10
LIKE => E05
Concat => F01
WITH => Q03
. => E01""")
_s('subqueries',r"""Table sub => Q03
Correlated|EXISTS => Q10
Volatile => F16
. => Q09""")
_s('graph-.*','. => Q17')
_s('dml-syntax','. => U11'); _s('debugging-statements','. => F23'); _s('data-control-language','. => H10'); _s('export-statements','. => H10'); _s('load-statements','. => H10')
_s('procedural-language',r"""EXECUTE => H07
TRANSACTION|Transactions => H08
CALL => H05
. => H06""")
_s('data-definition-language',r"""ROW ACCESS|DATA.POLICY|[Rr]ow access => H11
Table path => Q01
MATERIALIZED VIEW => U03
EXTERNAL SCHEMA|EXTERNAL TABLE => U14
(CREATE|DROP|ALTER) (AGGREGATE )?FUNCTION.*JavaScript|JavaScript UDAF => H02
AGGREGATE FUNCTION|(CREATE|DROP|ALTER) FUNCTION|function_body => H01
TABLE FUNCTION => H04
PROCEDURE => H05
PROPERTY GRAPH => Q17
VIEW statement|VIEW => U02
partition|clustering|CONSTRAINT|KEY => U13
SNAPSHOT TABLE|TABLE (CLONE|COPY|LIKE) => U12
CREATE TABLE statement => U01
(CREATE|ALTER|DROP|UNDROP) .*(SCHEMA|TABLE|COLUMN)|view_column => U12
privacy_policy => A05
Default project in view => U02
Default project in proc => H05
. => H10""")
# Sections of the fourth level: these rules first, then the rules of their own title, then the group of the section they stand in.
H4=[('query-syntax',t,g) for t,g in (('^(un)?pivot_operator','Q13'),('^tablesample_operator','Q15'),('^match_recognize','Q16'),('^graph_table','Q17'),('^table_name|^field_path|Visibility in the SELECT','Q01'),('SYSTEM_TIME','Q20'),('^query_expr|^cte_name','Q03'),
 ('^unnest_operator|unnesting','Q11'),('^MEASURES clause functions|Order-sensitive aggregate','Q16'),('^(ON|USING) ','Q04'))]+[('data-types',t,g) for t,g in (('^Ordering NULLs','Q12'),('floating points?( types)?$','T05'),('generated values','F10'),('^Parameterized decimal','T04'),('^Tuple syntax','T12'))]+[
 ('lexical','^Time zone$','T08'),('lexical','quoted literals|string and bytes','T02')]
def section_group(page,title,level='h2',parent=None):
    if level=='h4':
        if re.search(r'^Examples?$| examples$|^Common tables|^Arguments$',parent or '') or page=='window-function-calls': return '-'
        for p,t,g in H4:
            if p==page and re.search(t,title): return g
    for p,t,g in SEC:
        if re.fullmatch(p,page) and re.search(t,title): return g
    if level=='h4' and parent: return section_group(page,parent)
