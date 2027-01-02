import FlowErrorAbruptRequest
import FlowClassOrdinarySet

/-!
The Script's top-level this points at the prepared global. Loading a
variable does not pass that object as the builtin's receiver. The
counterfactual trace shows the distinct thrown object and heap that
would be observed if the reference retained the global as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorAbrupt (declared first poisoned setup globals traps insert)

def setupPlan (strict : Bool) : Code Store Unit :=
  let goal := Objects.TopLevel.Goal.script strict
  fetch (Objects.TopLevel.Env.declare ⟨{},[]⟩ goal toStringKey .variable) fun env =>
    (fresh {}).bind fun fn =>
      (fresh {}).bind fun a =>
        (fresh {}).bind fun b =>
          fetch (insert env.target nameKey a) fun names =>
          fetch (insert names messageKey b) fun both =>
          (fresh (({} : Objects.Object).put toStringKey (.data (.object fn) true false true))).bind fun _ =>
            (fresh both).bind fun global =>
              require (goal.thisValue global = .object global) (.done ())

theorem prepared (strict : Bool) : Trace (setupPlan strict) initial () setup := by
  cases strict <;> exact trace_iff.mpr rfl

def assign : Code Store Unit :=
  (AnnexIteration.read traps 22 toStringKey (.object 22) 1).bind fun
    | .normal fn =>
      (Flow.OrdinaryAccess.set (AnnexIteration.fire traps) 23 toStringKey fn (.object 23) 1).bind fun
        | .normal true => .done ()
        | _ => .blocked "global assignment failed"
    | _ => .blocked "missing Error method"

theorem assigned : Trace assign setup () globals := by
  obtain ⟨_,_,_,_,src,written,_⟩ := ErrorAbrupt.unbound false
  refine bind_iff.mpr ⟨_,_,AnnexIteration.read_iff.mpr src,?_⟩
  dsimp only
  rw [Trace,trace_iff,sequence,implementation_eq
    (Flow.OrdinaryAccess.set_iff (AnnexIteration.models traps) ..),Objects.set_iff.mp written]
  rfl

def lookupCall (receiver : V) : Code Store (Objects.Completion V) :=
  (AnnexIteration.read traps 23 toStringKey (.object 23) 1).bind fun
    | .normal fn => require (fn = .object 19)
        (ErrorTextComposition.invoke (ops traps) traps receiver)
    | _ => .blocked "global must resolve to the selected method"

theorem loaded (value : V) :
    effect (lookupCall value) globals =
      Objects.ErrorText.invoke (ops traps) traps globals value := by
  obtain ⟨_,_,_,_,_,_,seen,_⟩ := ErrorAbrupt.unbound false
  rw [lookupCall,sequence,AnnexIteration.read_eq,Objects.get_iff.mp seen]
  dsimp only [Bind.bind,Option.bind]
  rw [require,ite_eq_left rfl,ErrorTextComposition.invoke_eq]

def bare (strict : Bool) (receiver : V) :=
  (setupPlan strict).bind fun _ => assign.bind fun _ => lookupCall receiver

theorem unbound (strict : Bool) :
    Trace (bare strict .undef) initial .typeError globals := by
  refine then_iff.mpr ⟨_,prepared strict,then_iff.mpr ⟨_,assigned,?_⟩⟩
  rw [Trace,trace_iff,loaded]
  exact (ErrorAbrupt.unbound strict).2.2.2.2.2.2.2

theorem counterfactual (strict : Bool) :
    Trace (bare strict (.object 23)) initial (.throwValue (.object globals.nodes.length))
      (globals.allocate (ErrorAbrupt.testError (ascii "name lookup should not be performed"))).2 := by
  refine then_iff.mpr ⟨_,prepared strict,then_iff.mpr ⟨_,assigned,?_⟩⟩
  rw [Trace,trace_iff,loaded]
  exact ErrorAbrupt.global_would_throw

end JsProof.Test262.ErrorAbruptComposition
