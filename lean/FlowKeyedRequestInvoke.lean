import FlowKeyedRequestCallback

/-!
The closure is recovered from the current store before recording the
invocation. The modeled Call is the same component used by the generic
insertion machine, including its exceptional completion and effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


def body (self : V) (args : List V) : Body → Plan Reply
  | .plain none e => finish e
  | .plain (some w) e => changed w e
  | .probe a n x => probe self args a n x
  | .countThrow x delta => count x delta
  | .capture x => (put x (ClassDefault.argument args)).bind fun _ => .done (.normal .undef)

theorem body_eq (s : KeyedRequest.State) (self : V) (args : List V) (b : Body) :
    effect (body self args b) s = KeyedRequest.body s self args b := by
  cases b with
  | plain mutation action =>
    cases mutation with
    | none => exact finish_eq ..
    | some => exact changed_eq ..
  | probe => exact probe_eq ..
  | countThrow => exact count_eq ..
  | capture x =>
    rw [body,Flow.Linear.resume,put_eq,KeyedRequest.body];rfl

def invoke : KeyedInsertion.Call KeyedRequest.State := fun fn self args =>
  match fn with
  | .object i => .read fun s =>
    fetch (handler s i) fun b =>
      .write (called s i self args) (body self args b)
  | _ => .blocked "callback object required"

theorem invokes : KeyedInsertion.Models invoke methods := by
  intro fn self args s
  change effect (invoke fn self args) s = KeyedRequest.call s fn self args
  cases fn with
  | object i =>
    dsimp only [invoke,effect,KeyedRequest.call]
    apply lookup_eq;intro b
    rw [effect,body_eq]
  | _ => rfl

theorem once (ran : Trace (invoke v self args) s r t) :
    ∃ i b, v = .object i ∧ handler s i = some b ∧
      Trace (body self args b) (called s i self args) r t ∧
      t.history = ⟨i,self,args⟩ :: s.history := by
  rw [Trace,trace_iff,invokes] at ran
  obtain ⟨i,b,eq,found,step,log⟩ := called_once ran
  exact ⟨i,b,eq,found,by rw [Trace,trace_iff,body_eq];exact step,log⟩

theorem events {q : Keyed.Insert.Request} {out : Keyed.Insert.Response KeyedRequest.State}
    (ran : Trace (KeyedInsertion.invoke methods invoke q) s (out.phase,out.result) out.store) :
    Events s q out := KeyedRequest.events ((KeyedInsertion.invoke_iff invokes).mp ran)

end JsProof.Test262.KeyedRequestComposition
