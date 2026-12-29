import Test262UriSurrogates

/-!
Every single unescaped code unit, including an isolated surrogate, passes through Decode. The bare percent is excluded at its position. Dense literal arrays supply the original input, and a second table can supply the expected output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriUnits
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call checked checked_iff)
open NumericSpaces (Steps)

theorem steps (bound : stop ≤ 2^53) (each : ∀ i, i < stop → step i) :
    Steps step stop 0 := by
  have run := Steps.complete step 0 stop (by rw [Nat.zero_add];exact bound)
    (fun i _ h => each i (by rw [Nat.zero_add] at h;exact h))
  rw [Nat.zero_add] at run
  exact run

inductive Raw (m : Mode) : Nat → Prop where
  | skip : Raw m 37
  | read (keep : i ≠ 37) (created : Make [i]) (value : Call (decoder m) [i] (.normal [i])) :
      Raw m i

theorem raw (m : Mode) (small : i < 65536) : Raw m i := by
  by_cases percent : i = 37
  · subst i;exact .skip
  have made := make_one small
  exact .read percent made (UriSurrogates.decoded made.valid made.valid (.unit percent .done))

theorem all_units (m : Mode) : Steps (Raw m) 65536 0 :=
  steps (by decide) (fun _ h => raw m h)

def text (s : Text) := Objects.Value.primitive (.text s)

def check (m : Mode) : List Text → List Text → Bool
  | [],[] => true
  | u::xs,v::ys => checked (encoder m) u (.normal v) && check m xs ys
  | _,_ => false

inductive Checked (m : Mode) : List Text → List Text → Prop where
  | done : Checked m [] []
  | next (pass : Call (encoder m) u (.normal v)) (rest : Checked m xs ys) :
      Checked m (u::xs) (v::ys)

theorem check_iff : check m xs ys = true ↔ Checked m xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨fun _ => .done,fun _ => rfl⟩
    · exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | cons x xs ih =>
    cases ys
    · exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    · rw [check,Bool.and_eq_true,checked_iff,ih]
      refine ⟨fun h => .next h.1 h.2,?_⟩
      intro h;cases h with | next a b => exact ⟨a,b⟩

theorem Checked.length (ok : Checked m xs ys) : xs.length = ys.length := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem Checked.index (ok : Checked m xs ys) (hi : i < xs.length) (hj : i < ys.length) :
    Call (encoder m) xs[i] (.normal ys[i]) := by
  induction ok generalizing i with
  | done => cases hi
  | next first _ ih =>
    cases i with
    | zero => exact first
    | succ n => exact ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

def Item (m : Mode) (xs ys : List Text) (fromTable : Bool) (i : Nat) : Prop :=
  ∃ u v, StringUnits.DenseRead (array text xs) 1 i (text u) ∧
    (if fromTable then StringUnits.DenseRead (array text ys) 1 i (text v) else v = u) ∧
    Call (encoder m) u (.normal v)

theorem Checked.lookup (ok : Checked m xs ys) (bound : xs.length ≤ Arrays.maxLength)
    (target : fromTable = false → ys = xs) (hi : i < xs.length) : Item m xs ys fromTable i := by
  have hj : i < ys.length := ok.length ▸ hi
  refine ⟨xs[i],ys[i],indexed text bound hi,?_,ok.index hi hj⟩
  split
  next => exact indexed text (ok.length ▸ bound) hj
  next no =>
    have eq := target (Bool.eq_false_iff.mpr no)
    subst ys;rfl

theorem Checked.loop (ok : Checked m xs ys) (bound : xs.length ≤ Arrays.maxLength)
    (target : fromTable = false → ys = xs) :
    Steps (Item m xs ys fromTable) xs.length 0 :=
  steps (Nat.le_trans bound (by decide)) (fun _ => ok.lookup bound target)

end JsProof.Test262.UriUnits
