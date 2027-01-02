import JSourceMutableCompare

/-! A successful comparison includes proof of equivalence or a separating call in both models. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

variable {post : E .t_state} {b jump : Bool}

inductive Param.Verdict where
  | equivalent
  | different (args : List Flow.Val)

def Param.decide (p q : List Param.Command) : Param.Verdict :=
  if Param.form p = Param.form q then .equivalent
  else .different (Param.probe (Param.form p) (Param.form q))

def Param.compare (left right : String) : Option Param.Verdict := do
  let p ← Param.accept left
  let q ← Param.accept right
  return Param.decide p q

def Param.Separates (cfg : Input) (p q : List Param.Command) (args : List Flow.Val) : Prop :=
  ∃ st cx a b, a ≠ b ∧ Param.Slot st cx (GuardInput.actual args) ∧
    Param.returns cfg st cx p a ∧ Param.returns cfg st cx q b ∧
    ∀ s, Flow.Runs (system (Param.program p)) (call (Param.program p) "run" args) s (.ok a) s ∧
      Flow.Runs (system (Param.program q)) (call (Param.program q) "run" args) s (.ok b) s

theorem Param.counterexample (cfg : Input) (p q : List Param.Command)
    (different : Param.form p ≠ Param.form q) :
    Param.Separates cfg p q (Param.probe (Param.form p) (Param.form q)) := by
  let args := Param.probe (Param.form p) (Param.form q)
  obtain ⟨s,c,slot⟩ := Param.probe_available (Param.form p) (Param.form q)
  refine ⟨s,c,Param.compute p (GuardInput.actual args),Param.compute q (GuardInput.actual args),
    ?_,slot,?_,?_,fun world => ⟨Param.calling p args world,Param.calling q args world⟩⟩
  · rw [Param.normal,Param.normal]
    exact Param.distinguish _ _ different
  · exact (Param.returns_iff slot cfg p _).mpr (Param.normal _ _)
  · exact (Param.returns_iff slot cfg q _).mpr (Param.normal _ _)

def Param.Correct (cfg : Input) (left right : String) (result : Param.Verdict) : Prop :=
  ∃ p q, Flow.parse left = .ok (Param.program p) ∧ Flow.parse right = .ok (Param.program q) ∧
    match result with
    | .equivalent =>
      Param.SameCall (Param.program p) (Param.program q) ∧ Param.SameBody cfg p q
    | .different args =>
      Param.Separates cfg p q args ∧ ¬Param.SameCall (Param.program p) (Param.program q) ∧
        ¬Param.SameBody cfg p q

theorem Param.correct (cfg : Input) {left right : String} {verdict : Param.Verdict}
    (result : Param.compare left right = some verdict) : Param.Correct cfg left right verdict := by
  unfold Param.compare at result
  cases hp : Param.accept left with
  | none => rw [hp] at result; cases result
  | some p =>
    cases hq : Param.accept right with
    | none => rw [hp,hq] at result; cases result
    | some q =>
      rw [hp,hq] at result
      cases result
      refine ⟨p,q,(Param.accept_iff _ _).mp hp,(Param.accept_iff _ _).mp hq,?_⟩
      unfold Param.decide
      by_cases eq : Param.form p = Param.form q
      · rw [ite_eq_left eq]
        exact ⟨(Param.flow_iff p q).mpr eq,(Param.body_iff cfg p q).mpr eq⟩
      · have ne := eq
        rw [ite_eq_right ne]
        exact ⟨Param.counterexample cfg p q ne,fun h => ne ((Param.flow_iff _ _).mp h),
          fun h => ne ((Param.body_iff cfg _ _).mp h)⟩

theorem Param.complete {left right : String} {p q : List Param.Command}
    (a : Flow.parse left = .ok (Param.program p)) (b : Flow.parse right = .ok (Param.program q)) :
    Param.compare left right = some (Param.decide p q) := by
  rw [Param.compare,(Param.accept_iff _ _).mpr a,(Param.accept_iff _ _).mpr b]
  rfl

theorem Param.equivalent_iff {left right : String} {p q : List Param.Command}
    (a : Flow.parse left = .ok (Param.program p)) (b : Flow.parse right = .ok (Param.program q)) :
    Param.compare left right = some .equivalent ↔ Param.SameCall (Param.program p) (Param.program q) := by
  rw [Param.complete a b,Param.flow_iff,Param.decide]
  split <;> simp_all

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.counterexample
#print axioms JsProof.JSCert.Source.Param.correct
#print axioms JsProof.JSCert.Source.Param.complete
#print axioms JsProof.JSCert.Source.Param.equivalent_iff
