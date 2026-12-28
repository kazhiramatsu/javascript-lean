import Test262TryFunctionCaller

/-!
Every row is invoked in source order on the preceding store. The final zero-failure monitor implies zero failures immediately after each call, including those in which a caller could suppress a thrown Test262Error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFunction
open GeneratorMeta (unpack repack)
open TryLoop (Store)

inductive Runs : List Row → Store → Store → Prop
  | nil : Runs [] s s
  | cons : Row.Proved r s u → Runs rs u t → Runs (r :: rs) s t

def rows : List Row → Store → Option Store
  | [],s => some s
  | r :: rs,s => do
    let t ← r.run s
    rows rs t

theorem rows_iff {rs s t} : rows rs s = some t ↔ Runs rs s t := by
  constructor
  · induction rs generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons r rs ih =>
      rw [rows]
      intro ok
      obtain ⟨_,one,tail⟩ := unpack ok
      exact .cons (row_iff.mp one) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => rw [rows];exact repack (row_iff.mpr one) ih

theorem Runs.preserve {rs s t} (ok : Runs rs s t) : s.failed ≤ t.failed := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons one _ ih => exact Nat.le_trans one.preserve ih

theorem Runs.every_call {rs s t} (ok : Runs rs s t) (clean : t.failed = 0) :
    ∀ r ∈ rs, ∃ z a u, r.body.Called (r.pre z) a u ∧ r.caller.matchesResult a = true ∧
      u.failed = 0 := by
  induction ok with
  | nil => intro _ mem;cases mem
  | @cons r s w rs t one more ih =>
    intro x mem
    cases mem with
    | tail _ hit => exact ih clean _ hit
    | head =>
      obtain ⟨a,u,ran,accepted,call⟩ := one
      have safe : u.failed ≤ w.failed := caller_safe r.id a r.caller [] _ _ call
      have le := Nat.le_trans safe more.preserve
      rw [clean] at le
      exact ⟨s,a,u,ran,accepted,Nat.eq_zero_of_le_zero le⟩

structure Program where
  first : Row
  rest : List Row
  deriving Lean.ToExpr

def check (p : Program) :=
  match rows (p.first :: p.rest) {} with
  | some t => decide (0 < t.compared) && decide (t.failed = 0)
  | none => false

def Observed (p : Program) :=
  ∃ t, Runs (p.first :: p.rest) {} t ∧ 0 < t.compared ∧ t.failed = 0

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases e : rows (p.first :: p.rest) {} with
    | none => rw [e] at h;cases h
    | some t =>
      rw [e] at h
      dsimp only at h
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      exact ⟨_,rows_iff.mp e,h⟩
  · rintro ⟨_,h,lt,ok⟩
    rw [check,rows_iff.mpr h]
    dsimp only
    rw [decide_eq_true lt,decide_eq_true ok]
    rfl

end JsProof.Test262.TryFunction
