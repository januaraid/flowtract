import Cost.Runs
import Init.Internal.Order.While
import Cost.Count
import Generator.Sha256

/-!
# SHA-256: how many blocks are worked on

The function of the product, `Generator.Sha256.hex`, is written with loops over a mutable array, and its block function
is no argument. So the theorems of the kind of `OnFlowtract.Splits` do not apply, and the loop is written once more
with the block function as an argument in any monad (`hexWith`). **`hexWith` in the monad `Id` with the block function of
the product is `hex`** (`hex_eq`, by `rfl`): if the product changes, that proof fails. In the monad that counts, the
same text gives the number of blocks.

**This counts blocks and nothing inside a block.** The time once lost in SHA-256 was lost inside one block (numbers kept as objects, code that was interpreted):
a constant factor, for which the bound here was as true as it is now. Nor is the counted function the one that runs: the program
runs `blockRun` in the place of `block` (`@[csimp]`, proved equal by `block_eq`). `hex` calls it as often as `block`, so the number is right;
its cost is not spoken of. `#runs` below is asked of `hex` only and would fail for `block`.
-/

namespace OnFlowtract.Blocks
open Generator.Sha256 Cost

/-- The padded text of `hex`. -/
def padded (data : ByteArray) : ByteArray := Id.run do
  let bits : Nat := data.size * 8
  let mut d := data.push 0x80
  while d.size % 64 != 56 do
    d := d.push 0
  for i in [0:8] do
    d := d.push (UInt8.ofNat ((bits >>> (8 * (7 - i))) % 256))
  return d

def digits (h : Array UInt32) : String := Id.run do
  let mut s := ""
  for x in h do
    for i in [0:8] do
      s := s.push (hexDigit ((x >>> (UInt32.ofNat (4 * (7 - i)))) &&& 0xf))
  return s

/-- The text of `hex`, with the block function as an argument. -/
def hexWith {m : Type → Type} [Monad m] (blk : Array UInt32 → ByteArray → Nat → m (Array UInt32)) (data : ByteArray) : m String := do
  let d := padded data
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
    0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for i in [0:d.size / 64] do
    h ← blk h d (64 * i)
  return digits h

/-- `hexWith` is the function of the product, up to the replacement of `block` named above. -/
theorem hex_eq (data : ByteArray) : hex data = hexWith (m := Id) block data := rfl

/-- The block function of the product, each use counted as one. -/
def counted (h : Array UInt32) (data : ByteArray) (off : Nat) : Count (Array UInt32) := ⟨block h data off, 1⟩

theorem size_push (b : ByteArray) (x : UInt8) : (b.push x).size = b.size + 1 := Array.size_push ..

theorem size_pushes (g : Nat → UInt8) : ∀ (l : List Nat) (d : ByteArray), (l.foldl (fun d i => d.push (g i)) d).size = d.size + l.length
  | [], _ => rfl
  | x :: l, d => by rw [List.foldl_cons, size_pushes g l, size_push, List.length_cons]; omega

/-- Filling up to 56 bytes behind a multiple of 64 takes fewer than 64 bytes. -/
theorem fill_size (f : Unit → ByteArray → Id (ForInStep ByteArray))
    (hf : f = fun _ d => if d.size % 64 != 56 then .yield (d.push 0) else .done d) :
    ∀ (n : Nat) (d : ByteArray), (120 - d.size % 64) % 64 = n → (Lean.Loop.forIn (m := Id) .mk d f).size ≤ d.size + n ∧
      (Lean.Loop.forIn (m := Id) .mk d f).size % 64 = 56 := by
  intro n
  induction n with
  | zero =>
    intro d hd
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have : d.size % 64 = 56 := by omega
    subst hf
    simp only [this]
    exact ⟨Nat.le_refl _, this⟩
  | succ n ih =>
    intro d hd
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have h : (d.size % 64 != 56) = true := by simp; omega
    have := ih (d.push 0) (by rw [size_push]; omega)
    rw [size_push] at this
    subst hf
    simp only [h]
    exact ⟨Nat.le_trans this.1 (by omega), this.2⟩

theorem padded_size (data : ByteArray) : (padded data).size ≤ data.size + 72 := by
  have h := fill_size _ rfl _ (data.push 0x80) rfl
  rw [size_push] at h
  unfold padded
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  refine Nat.le_trans (Nat.le_of_eq (size_pushes _ _ _)) ?_
  refine Nat.le_trans (Nat.add_le_add_right h.1 _) ?_
  simp [Std.Legacy.Range.size]
  omega

/-- **The blocks worked on are linear in the bytes**: at most one for every 64 bytes, and two more. -/
theorem hex_blocks (data : ByteArray) :
    (hexWith counted data).val = hex data ∧ (hexWith counted data).ticks ≤ data.size / 64 + 2 := by
  have h : (hexWith counted data).ticks = (padded data).size / 64 := by
    unfold hexWith counted
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Count.ticks_bind, Count.ticks_pure]
    rw [Count.ticks_forIn _ _ _ 1 (fun _ _ => rfl) (fun _ _ => ⟨_, rfl⟩)]
    simp
  refine ⟨?_, by have := padded_size data; omega⟩
  rw [hex_eq]
  unfold hexWith counted
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Count.val_bind, Count.val_forIn, Count.val_pure]
  rfl

#runs Generator.Sha256.hex

end OnFlowtract.Blocks
