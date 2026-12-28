import Test262WhileEvalHalf
import Test262WhileGuardLaws

/-!
Every move refers to the value after the postfix increment. A split decision requires the actual rounded Number, its rendering and its split fields. A failed conversion rejects the plan. Only the direct eval moves are unconditional.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open ForOf (Exit Scalar)
open GeneratorMeta (unpack)
open ClassicForUpdate (Exact)
open JsProof.Values (Number)

inductive Mode where
  | direct
  | split
  deriving Lean.ToExpr, DecidableEq

inductive Move where
  | inner
  | skip
  | count
  deriving DecidableEq

def selected (m : Mode) (n : Nat) : Option Move :=
  match m with
  | .direct => some .inner
  | .split => do
    let r ← observe n
    pure (if r.skip then .skip else .count)

inductive Selected : Mode → Nat → Move → Prop
  | inner : Selected .direct n .inner
  | skip : Computed n r → 1 < r.parts.length → Selected .split n .skip
  | count : Computed n r → r.parts.length ≤ 1 → Selected .split n .count

theorem selected_iff : selected m n = some e ↔ Selected m n e := by
  constructor
  · intro h
    cases m with
    | direct => cases h;exact .inner
    | split =>
      rw [selected] at h
      obtain ⟨r,seen,h⟩ := unpack h
      have verified := branch _ _ seen
      cases skip : r.skip with
      | false =>
        rw [skip] at h;cases h
        exact .count verified.1 (Nat.not_lt.mp (fun bad => by
          have go := verified.2.mpr bad;rw [skip] at go;cases go))
      | true =>
        rw [skip] at h;cases h
        exact .skip verified.1 (verified.2.mp skip)
  · intro h
    cases h with
    | inner => rfl
    | @skip _ r known yes =>
      have seen := observe_iff.mpr known
      have choose := (branch _ _ seen).2.mpr yes
      rw [selected,seen]
      change some (if r.skip then _ else _) = _
      rw [choose];rfl
    | @count _ r known no =>
      have seen := observe_iff.mpr known
      have choose : r.skip ≠ true := fun bad => Nat.not_lt.mpr no ((branch _ _ seen).2.mp bad)
      rw [selected,seen]
      change some (if r.skip then _ else _) = _
      rw [ite_eq_right choose]

def plan (m : Mode) : Nat → Nat → Option (List Move)
  | 0,_ => some []
  | n+1,i => do
    let e ← selected m (i+1)
    pure (e :: (← plan m n (i+1)))

inductive Plan (m : Mode) : Nat → Nat → List Move → Prop
  | done : Plan m 0 i []
  | next : Selected m (i+1) e → Plan m n (i+1) es → Plan m (n+1) i (e::es)

theorem plan_iff : plan m n i = some es ↔ Plan m n i es := by
  induction n generalizing i es with
  | zero =>
    constructor
    · intro h;cases h;exact .done
    · intro h;cases h;rfl
  | succ n ih =>
    constructor
    · intro h
      rw [plan] at h
      obtain ⟨e,ok,h⟩ := unpack h
      obtain ⟨_,later,h⟩ := unpack h
      cases h
      exact .next (selected_iff.mp ok) (ih.mp later)
    · intro h
      cases h with
      | next a b =>
        rw [plan]
        refine GeneratorMeta.repack (selected_iff.mpr a) ?_
        exact GeneratorMeta.repack (ih.mpr b) rfl

theorem Plan.length (h : Plan m n i es) : es.length = n := by
  induction h with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem increments {i n : Nat} (safe : i+n ≤ 2^53) :
    ∀ x, i ≤ x → x < i+n → Exact x ∧ Exact (x+1) := by
  intro x _ hi
  exact ⟨Number.natural_exact (Nat.le_trans (Nat.le_of_lt hi) safe),
    Number.natural_exact (Nat.le_trans hi safe)⟩

end JsProof.Test262.WhileEval
