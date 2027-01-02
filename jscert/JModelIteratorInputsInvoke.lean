import JModelIteratorInputsForward

/-!
Only explicit call permits a TypeError while computing the receiver. Normal values cross the heap boundary after the arguments and restore the caller's symbol and local state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
def after (q : Request) : Objects.Completion V → Code IteratorApply.Env (Objects.Completion V)
  | .typeError =>
    match q.style with
    | .explicitCall => .done .typeError
    | _ => .blocked "receiver failed before invocation"
  | .throwValue _ => .blocked "receiver evaluation threw"
  | .normal self => (args q).bind fun xs => heap.embed (invokeMethod q self xs)

def invoke (q : Request) := (receive q).bind (after q)

theorem invoke_eq (q : Request) (s : IteratorApply.Env) :
    effect (invoke q) s = IteratorInputs.invoke s q := by
  rw [invoke,sequence,receive_eq,IteratorInputs.invoke]
  apply continue_eq
  rintro ⟨tag,t⟩
  cases tag with
  | typeError => dsimp only [after]; cases q.style <;> rfl
  | throwValue => rfl
  | normal self =>
    dsimp only [after]
    rw [sequence,args_eq]
    apply continue_eq
    rintro ⟨xs,u⟩
    rw [Flow.Linear.Cell.embedded,method_eq]
    change (IteratorInputs.apply q u.heap self xs).map (IteratorInputs.lift u) = _
    cases IteratorInputs.apply q u.heap self xs with
    | none => rfl
    | some r => obtain ⟨_,_⟩ := r; rfl

def Projected (s : IteratorApply.Env) (q : Request)
    (result : Objects.Completion V) (u : IteratorApply.Env) : Prop :=
  ∃ exit t, Received s q (exit,t) ∧ Ends (after q exit) t result u

theorem projected_iff :
    Projected s q result u ↔ IteratorInputs.Invoked s q (result,u) := by
  constructor
  · rintro ⟨exit,t,read,ran⟩
    cases exit with
    | normal val =>
      obtain ⟨xs,z,actuals,done⟩ := AsyncMachine.bind.mp ran
      obtain ⟨mem,called,rfl⟩ := IteratorApply.embedded.mp done
      exact .dispatched (r := (result,mem)) (received_iff.mp read) (args_iff.mp actuals)
        (method_iff.mp called)
    | throwValue => cases relation.mp ran
    | typeError =>
      rw [after] at ran
      cases style : q.style <;> rw [style] at ran
      · cases relation.mp ran
      · obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp ran)
        exact .early (received_iff.mp read) style
      · cases relation.mp ran
  · intro run
    generalize eq : (result,u) = out at run
    cases run with
    | early read style =>
      cases eq
      refine ⟨.typeError,_,received_iff.mpr read,?_⟩
      rw [after,style]
      exact relation.mpr .done
    | @dispatched v t xs z out read actuals called =>
      obtain ⟨tag,mem⟩ := out
      cases eq
      exact ⟨.normal v,t,received_iff.mpr read,AsyncMachine.bind.mpr ⟨xs,z,args_iff.mpr actuals,
        IteratorApply.embedded.mpr ⟨mem,method_iff.mpr called,rfl⟩⟩⟩

theorem project (run : Ends (invoke q) s result u) : Projected s q result u := by
  obtain ⟨tag,t,input,ran⟩ := AsyncMachine.bind.mp run
  exact ⟨tag,t,checked input,ran⟩

end JsProof.JSCert.Registered.IteratorInputVM
