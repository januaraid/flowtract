#!/usr/bin/env bash
# bash measure/kernel.sh <work dir>   (after lake build GModel Candidates) — time to check counterexample-like
# facts by `decide +kernel` (kernel evaluation only) for growing inputs. One Lean process per line.
set -eu
work=$1; mkdir -p "$work"
cat > "$work/head.txt" <<'H'
import Candidates.Nondeterminism
open GModel
set_option maxRecDepth 100000
def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def db (t u : Table) : Database := fun n => if n = "t" then some t else some u
def rows (n k : Nat) : Table := (List.range n).map fun i => [.int (i % k : Nat), .int (i : Nat), .str "status"]
def dedup : Rel := .filter (.call .eq [.col 3, .lit (.int 1)]) (.window [.col 0] [(.col 1, ⟨true⟩)] .rowNumber (.table "t"))
def sums : Rel := .agg [.col 0] [.sum (.col 1), .countStar] (.table "t")
def join : Rel := .join .left 3 3 (.call .eq [.col 0, .col 3]) (.table "t") (.table "u")
def stack : Nat → Rel
  | 0 => .table "t"
  | n + 1 => .filter (.call .le [.lit (.int 0), .col 1]) (.project [.col 0, .call .add [.col 1, .lit (.int 1)], .col 2] (stack n))
def ok (q : Rel) (t u : Table) (n : Nat) : Bool :=
  let d := q.run w0 .id (db t u); d.errs.isEmpty && d.ok && decide (d.rows.length = n)
H
run() { cat "$work/head.txt" > "$work/m.lean"; echo "$2" >> "$work/m.lean"
  local s e; s=$(date +%s%N); r=0; timeout 300 lake env lean "$work/m.lean" > "$work/m.out" 2>&1 || r=$?; e=$(date +%s%N)
  echo "$1 exit=$r $(( (e-s)/1000000 )) ms"; }
run "first start (not counted)" ""
run "baseline (definitions only)" ""
for n in 10 40 100 200; do
  run "dedup $n rows, 5 keys" "example : ok dedup (rows $n 5) [] 5 = true := by decide +kernel"
  run "sum per key $n rows, 5 keys" "example : ok sums (rows $n 5) [] 5 = true := by decide +kernel"
done
for n in 10 20 40; do run "left join $n x $n" "example : ok join (rows $n $n) (rows $n $n) $n = true := by decide +kernel"; done
for n in 1 5 20 50; do run "$n stacked project+filter, 10 rows" "example : ok (stack $n) (rows 10 5) [] 10 = true := by decide +kernel"; done
for n in 4 5 6 7; do run "list of all orders, $n tied rows" "example : (Candidates.Nondeterminism.results (Candidates.Nondeterminism.ties $n)).length = [1,1,2,6,24,120,720,5040].getD $n 0 := by decide +kernel"; done
