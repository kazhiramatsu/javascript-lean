import ObjectStringPaddingCycle
import NumberOrder

/-! An inductive counted loop. Its dynamic accumulator appends the
indexed code unit, independently of the block-copy implementation.
For every step the existing built-in interpreter evaluates both calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Build.FillLoop
open Values (Text Number)
variable {S : Type} {ops : Ops S} {h : Heap S} {s f : Text}
    {budget n i : Nat}

def text (s : Text) : Value := .primitive (.text s)
def number (i : Nat) : Value := .primitive (.number (Number.ofNat i))

theorem primitive (ok : Text.Representable s) (ops : Ops S) (h : Heap S) :
    toText ops h (text s) = some (.normal s,h) := by
  have yes : ops.codec.asText (text s) = some (.normal s) := by
    change (if allowed s then some (Completion.normal s) else none) = _
    rw [allowed_iff.mpr ok]
    rfl
  exact coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) yes)

def Responds (ops : Ops S) (h : Heap S) (budget : Nat) (s f : Text)
    (size : Nat) (side : Side) (units : Text) :=
  (Method.padding side).run budget ops h (text s) [number size,text f] =
    some ⟨.value (side.put s units),h,[.text (text s) (.normal s),
      .number (number size) (.normal (Number.ofNat size)),.text (text f) (.normal f)]⟩

theorem response (sv : Text.Representable s) (fv : Text.Representable f)
    (present : 0 < f.length) (bound : Fits budget (s.length+1+i)) (side : Side) :
    Responds ops h budget s f (s.length+1+i) side (fragment f (i+1)) := by
  let n := s.length+1+i
  have good : n ≤ ArraySearch.limit := Nat.le_trans bound (Nat.min_le_right ..)
  have lt : s.length < n := Nat.le_trans (Nat.le_refl _) (Nat.le_add_right ..)
  have body : Padded ops budget side s n h (some (text f)) (pad side s n f) h
      [.text (text f) (.normal f)] := .explicit lt (primitive fv ops h) (.inr bound)
  have padResult := padding_iff.mpr body
  rw [show pad side s n f = _ from loop_padding side s present i] at padResult
  apply step_iff.mpr
  refine ⟨s,h,[.number (number n) (.normal (Number.ofNat n)),.text (text f) (.normal f)],
    primitive sv ops h,?_,rfl⟩
  apply step_iff.mpr
  refine ⟨Number.ofNat n,h,[.text (text f) (.normal f)],rfl,?_,rfl⟩
  rw [ArraySearch.length_nat good]
  exact padResult

def exact (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n * 2^1074)

inductive Prefix (ops : Ops S) (h : Heap S) (budget n : Nat) (s f : Text) : Nat → Text → Prop
  | start : Prefix ops h budget n s f 0 []
  | step {i : Nat} : Prefix ops h budget n s f i before →
      (Number.ofNat i).lt (Number.ofNat n) = true →
      exact (i+1) → exact (i % f.length) → exact (s.length+1+i) →
      i % f.length < f.length → f.length*(i/f.length)+i%f.length = i →
      f.atUnit (i%f.length) = some [u] →
      Responds ops h budget s f (s.length+1+i) .start (before ++ [u]) →
      Responds ops h budget s f (s.length+1+i) .finish (before ++ [u]) →
      Prefix ops h budget n s f (i+1) (before ++ [u])

theorem safe (ok : n ≤ ArraySearch.limit) : n ≤ 2^53 :=
  Nat.le_trans ok (by decide)

theorem visits (ops : Ops S) (h : Heap S)
    (sv : Text.Representable s) (fv : Text.Representable f) (present : 0 < f.length)
    (bound : Fits budget (s.length+n)) (le : i ≤ n) :
    Prefix ops h budget n s f i (fragment f i) := by
  have representable : s.length + n ≤ ArraySearch.limit :=
    Nat.le_trans bound (Nat.min_le_right ..)
  have count := safe (Nat.le_trans (Nat.le_add_left ..) representable)
  induction i with
  | zero => rw [zero_fragment]; exact .start
  | succ i ih =>
    have within : i < n := le
    have next : Fits budget (s.length+1+i) := by
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      exact Nat.le_trans (Nat.add_le_add_left le _) bound
    obtain ⟨u,get,append⟩ := next_fragment present i
    have small := Nat.mod_lt i present
    have valid := safe (Nat.le_trans next (Nat.min_le_right ..))
    have rem := safe (Nat.le_trans (Nat.le_of_lt small) fv.2)
    rw [append]
    refine .step (ih (Nat.le_of_lt within)) ?_ (Number.natural_exact (Nat.le_trans le count))
      (Number.natural_exact rem) (Number.natural_exact valid) small (Nat.div_add_mod ..) get ?_ ?_
    · rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt within) count) count]
      exact decide_eq_true within
    · rw [← append]; exact response sv fv present next _
    · rw [← append]; exact response sv fv present next _

theorem finishes (ops : Ops S) (h : Heap S) (sv : Text.Representable s)
    (fv : Text.Representable f) (present : 0 < f.length)
    (bound : Fits budget (s.length+n)) :
    Prefix ops h budget n s f n (fragment f n) ∧
      (Number.ofNat n).lt (Number.ofNat n) = false ∧ (fragment f n).length = n := by
  have count := safe (Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans bound (Nat.min_le_right ..)))
  refine ⟨visits ops h sv fv present bound (Nat.le_refl _),?_,
    fragment_length (fun no => by rw [no] at present; cases present) n⟩
  rw [Number.natural_lt count count]
  exact decide_eq_false (Nat.lt_irrefl n)

end JsProof.Objects.Strings.Build.FillLoop
