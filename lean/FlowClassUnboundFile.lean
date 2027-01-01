import FlowClassUnboundAction

/-! Keep the hypothetical program separate from the accepted script.
    Both traces start in the same realm and include every allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperUnbound.UnboundFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout noCalls no_calls)
open DeleteRedirect (derived start reference normal operations errorId Constructed)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def Executed (p : Program) (r : Resolve) (left : Left) (a : Answer) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute p r left) CompoundEnv.initial)
    (Flow.VM.start (.done a) t)

theorem executed_iff {p r left a t} (ok : Implements machine left r) :
    Executed p r left a t ↔ p.action.run p.text r start = some (a,t) := by
  rw [Executed,Flow.Linear.trace_iff,execute_effect ok]

def Ordinary (p : Program) := Executed p (standard p.text) (receiverFirst p.text)

def Alternative (p : Program) := Executed p (changed p.text) (keyFirst p.text)

theorem distinct {p a t} (ran : Ordinary p a t) : ¬ Alternative p a t := by
  intro alt
  exact separate p.text p.action (((executed_iff (receiver_iff _)).mp ran).trans
    ((executed_iff (key_iff _)).mp alt).symm)

theorem receiver (p) : Ordinary p (.throwValue reference) normal :=
  (executed_iff (receiver_iff _)).mpr (standard_stops _ _)

theorem alternative (p) {t} (called : Constructed p.text t) :
    Alternative p (.throwValue (.object errorId)) t :=
  (executed_iff (key_iff _)).mpr (changed_stops called _)

def Accepted (p : Program) : Prop :=
  Ordinary p (.throwValue reference) normal ∧
  CompoundEnv.referenceMatch normal reference = true ∧ p.expected = .reference

theorem accepted_iff {p} : Accepted p ↔ Passed p :=
  and_congr_left' (executed_iff (receiver_iff _))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Accepted p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ SuperUnbound.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,h⟩
    exact ⟨ts,p,l,r,accepted_iff.mp h⟩
  · rintro ⟨ts,p,l,r,h⟩
    exact ⟨ts,p,l,r,accepted_iff.mpr h⟩

def Counterfactual (strict : Bool) (effective body reported : String) : Prop :=
  (bytes body).all (fun c => c.toNat ≤ 127) = true ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Accepted p ∧
    p.text = GeneratorMeta.ascii body ∧ (∀ a t, Ordinary p a t → ¬ Alternative p a t) ∧
    (∃ t, Constructed p.text t ∧ Alternative p (.throwValue (.object errorId)) t ∧
      CompoundEnv.referenceMatch t (.object errorId) = false) ∧
    reported = DeleteRedirect.mismatch "ReferenceError" "Test262Error"

theorem counterfactual_iff {strict effective body reported} :
    Counterfactual strict effective body reported ↔
      SuperUnbound.Counterfactual strict effective body reported := by
  constructor
  · rintro ⟨ascii,ts,p,l,r,ok,text,apart,⟨t,called,other,diff⟩,diag⟩
    refine ⟨ascii,ts,p,l,r,accepted_iff.mp ok,text,?_,
      ⟨t,called,(executed_iff (key_iff _)).mp other,diff⟩,diag⟩
    intro eq
    apply apart _ _ ok.1
    apply (executed_iff (key_iff _)).mpr
    exact eq.symm.trans (accepted_iff.mp ok).1
  · rintro ⟨ascii,ts,p,l,r,ok,text,_,⟨t,called,other,diff⟩,diag⟩
    exact ⟨ascii,ts,p,l,r,accepted_iff.mpr ok,text,fun _ _ => distinct,
      ⟨t,called,(executed_iff (key_iff _)).mpr other,diff⟩,diag⟩

end JsProof.Test262.SuperUnbound.UnboundFlow
