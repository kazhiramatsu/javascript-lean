import FlowEvalInheritedFault

/-!
The first two failures occur during validation, the last one during
assignment. Each assertion begins at its predecessor's post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalInheritedComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Values (Text)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Increment Before countWorld readBody inherited)
open EvalStrictnessComposition (invoke invoke_iff required observe observe_iff setupCount setupCount_eq)
open EvalInherited (directStrict directSloppy Rejection initial fault firstError secondError lastError)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
variable {s t u : State} {site : Site} {v : V} {text : Text} {why : Rejection}
  {strict : Bool} {p : EvalInherited.Program}

open EvalInherited (diagnose syntaxCtor)
variable {x y z : Text}

def syntaxCatch (text : Text) (why : Rejection) : Code State Unit :=
  (early directStrict text why).bind fun e => checkError e syntaxCtor

theorem syntax_iff : Trace (syntaxCatch text why) s () t ↔
    diagnose text = some why ∧ inherited (fault s).1 (fault s).2 = some (.object syntaxCtor) ∧
      t = (fault s).2 := by
  constructor
  · intro run
    obtain ⟨e,u,step,seen⟩ := bind_iff.mp run
    obtain ⟨read,ev⟩ := early_iff.mp step
    obtain ⟨_,_,eq⟩ := EvalInherited.failEarly_iff.mp ev
    obtain ⟨got,last⟩ := checkError_iff.mp seen
    rw [← eq]; exact ⟨read,got,last⟩
  · rintro ⟨read,got,rfl⟩
    exact bind_iff.mpr ⟨_,_,early_iff.mpr ⟨read,
      EvalInherited.failEarly_iff.mpr ⟨rfl,⟨_,read⟩,rfl⟩⟩,checkError_iff.mpr ⟨got,rfl⟩⟩

def assignment (text : Text) : Code State Unit :=
  (invoke directStrict text).bind fun
    | (unit,.thrown e) => require (unit = ⟨false,.assign⟩) (checkError e EvalStrictness.ctor)
    | _ => .blocked "unresolvable assignment succeeded"

theorem assignment_iff : Trace (assignment text) s () t ↔
    readBody text = some ⟨false,.assign⟩ ∧
    ∃ e, EvalStrictness.invoke directStrict text s = some (.thrown e,t) ∧
      inherited e t = some (.object EvalStrictness.ctor) := by
  constructor
  · intro run
    obtain ⟨⟨unit,c⟩,u,step,tail⟩ := bind_iff.mp run
    cases c with
    | thrown e =>
      obtain ⟨rfl,got⟩ := required.mp tail
      obtain ⟨ok,called⟩ := invoke_iff.mp step
      obtain ⟨obs,rfl⟩ := checkError_iff.mp got
      exact ⟨ok,e,called,obs⟩
    | _ => cases Flow.VM.execution_iff.mp tail
  · rintro ⟨decoded,e,called,obs⟩
    exact bind_iff.mpr ⟨_,_,invoke_iff.mpr ⟨decoded,called⟩,
      required.mpr ⟨rfl,checkError_iff.mpr ⟨obs,rfl⟩⟩⟩

def errors (x y z : Text) : Code State Unit :=
  (syntaxCatch x .reserved).bind fun _ =>
    (syntaxCatch y .objectEnv).bind fun _ => assignment z

theorem errors_iff : Trace (errors x y z) initial () t ↔
    EvalInherited.Denied x y z ∧ t = lastError.2 := by
  constructor
  · intro ran
    obtain ⟨_,a,rest⟩ := then_iff.mp ran
    obtain ⟨first,_,rfl⟩ := syntax_iff.mp a
    obtain ⟨_,b,c⟩ := then_iff.mp rest
    obtain ⟨second,_,rfl⟩ := syntax_iff.mp b
    obtain ⟨last,_,go,_⟩ := assignment_iff.mp c
    have info := EvalInherited.denied first second last
    exact ⟨info,(Prod.mk.inj (Option.some.inj (go.symm.trans info.rule3))).2⟩
  · rintro ⟨ok,rfl⟩
    exact then_iff.mpr ⟨firstError.2,syntax_iff.mpr ⟨ok.first,ok.observed1,rfl⟩,
      then_iff.mpr ⟨secondError.2,syntax_iff.mpr ⟨ok.second,ok.observed2,rfl⟩,
        assignment_iff.mpr ⟨ok.last,lastError.1,ok.rule3,ok.observed3⟩⟩⟩

end JsProof.Test262.EvalInheritedComposition
