import FlowAnnexBindingLocal
import FlowAnnexBarrierBlock
import Test262AnnexBindingCases

/-!
The thrown null reaches a simple catch identifier. The nested function
is copied directly to the variable environment. Its prototype and code
remain available for the subsequent typeof probe and invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBindingComposition
open Objects Flow.Linear AnnexBinding
open AnnexEval (State Home V Form Block Literal)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {form : Form} {s t : State} {x y : V} {strict : Bool} {n : Nat}


open AnnexEvalComposition (aliases aliases_eq evaluate evaluate_eq get)
open AnnexConflictComposition (release release_iff)

def handler (home : Home) (n : Nat) (form : Form) : TryFlow.Result V → Code State (TryFlow.Result V)
  | .thrown v =>
    (AnnexBarrierComposition.execute home [.namedCatch .f] ⟨form,.number n⟩ v).bind fun _ =>
      .done ((TryFlow.Result.normal (AnnexEval.blockValue form)).fill .undef)
  | result => .done (result.fill .undef)

def catching (home : Home) (n : Nat) (form : Form) :=
  (Flow.Plan.done (.thrown throwValue : TryFlow.Result V)).bind (handler home n form)

theorem handling (home : Home) (n : Nat) (form : Form) :
    Trace (catching home n form) (initialized home form)
      (.normal (some .undef)) (published home (initialized home form) (.number n)) := by
  unfold catching
  refine bind_iff.mpr ⟨_,_,.refl,?_⟩
  rw [handler]
  refine then_iff.mpr ⟨_,AnnexBarrierComposition.execute_iff.mpr
    (.publish (AnnexEval.selects form) (AnnexBarrier.eligible_iff.mp rfl)
      (into_binding home form (.number n))),?_⟩
  cases form <;> exact .refl

theorem catching_iff {result : TryFlow.Result V} :
    Trace (catching home n form) (initialized home form) result t ↔
    TryFlow.Execution .undef (TryFlow.raise throwValue)
      (some (catchHandler home form (.number n))) none (initialized home form) (result,t) := by
  constructor
  · intro ok
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique (handling ..) ok
    exact caught ..
  · intro ok
    cases (caught home form (.number n) throwValue).deterministic ok
    exact handling ..

def withCatch (home : Home) (n : Nat) (form : Form) : Code State Seen :=
  (aliases .absent home true
    (AnnexConflict.aliases [⟨.simpleCatch,.f⟩] form.declarations)).bind fun _ =>
      (get home .f).bind fun x =>
        (catching home n form).bind fun
        | .normal _ =>
          (get home .f).bind fun y =>
            (evaluate y .functionType).bind fun kind =>
              (evaluate y .call).bind fun returned =>
                (release home).bind fun _ => .done ({},[x,kind,returned])
        | _ => .blocked "unexpected abrupt catch result"

theorem tested {k : AnnexEval.Test} (yes : AnnexEval.evaluate s x k = some y) :
    Trace (evaluate x k) s y s := by
  rw [Trace,trace_iff,evaluate_eq,yes]
  rfl

theorem catch_runs (home : Home) (n : Nat) (form : Form) :
    Produces (withCatch home n form) {} (catchResult home n form) := by
  have init : Trace (aliases .absent home true
      (AnnexConflict.aliases [⟨.simpleCatch,.f⟩] form.declarations)) {} ()
      (initialized home form) := by
    rw [Trace,store_trace,aliases_eq,simple_catch]
  have installed := into_binding home form (.number n)
  refine then_iff.mpr ⟨_,init,bind_iff.mpr ⟨_,_,read_f (before_catch home form),?_⟩⟩
  refine bind_iff.mpr ⟨_,_,handling home n form,?_⟩
  refine bind_iff.mpr ⟨_,_,read_f installed.target,?_⟩
  refine bind_iff.mpr ⟨_,_,tested (recognizable installed.call),?_⟩
  refine bind_iff.mpr ⟨_,_,tested (k := .call) installed.call,?_⟩
  exact then_iff.mpr ⟨_,release_iff.mpr rfl,.refl⟩

end JsProof.Test262.AnnexBindingComposition
