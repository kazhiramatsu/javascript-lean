import JModelIteratorLivePlan
import Test262IteratorPass
import FlowClassBoxing

/-!
Receiver evaluation precedes the wrapper brand check. A Number wrapper retains the boxing events and the exact allocated object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBorrow
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V guarded)
open Iteration.Helper (Request)
open IteratorLive (Body)
open IteratorPass (Receiver Borrow)
open IteratorReplacement (Start Capture Access Perform)
variable {i : ObjectId} {h t : Memory} {self v : V} {q : Request} {b : Body}
  {fixed cls : Bool} {s : IteratorLive.State} {r : Receiver} {rs : List Receiver}
  {x : Borrow} {xs : List Borrow} {goal : Option Values.Datum}
  {items : List IteratorInputs.Atom} {vs : List V} {p : IteratorPass.Program}
open IteratorPass (receive boxes)
open Flow.ObjectWrapper (compile execution_iff)

def Acquire (h : Memory) : Receiver → V → Memory → Prop
  | .datum d,v,t => Ends (.done (.primitive d)) h v t
  | .object,v,t => ∃ i, v = .object i ∧
      Ends (FromClient.allocate {prototype := some root}) h i t
  | .box n,v,t => ∃ i log, v = .object i ∧
      Ends (compile boxes .call (.primitive (.number n))) h (.normal i,log) t

theorem acquire_iff : Acquire h r v t ↔ receive h r = some (v,t) := by
  cases r with
  | datum d =>
    constructor
    · intro ok
      cases relation.mp ok
      rfl
    · intro got
      cases got
      exact relation.mpr .done
  | object =>
    constructor
    · rintro ⟨i,rfl,hit⟩
      rw [receive,IteratorConsumerVM.allocate_iff.mp hit]
    · intro got
      cases got
      exact ⟨_,rfl,IteratorConsumerVM.allocate_iff.mpr rfl⟩
  | box n =>
    constructor
    · rintro ⟨i,log,rfl,hit⟩
      have ok := Boxing.run_iff.mpr
        (execution_iff (out := ⟨.normal i,t,log⟩) |>.mp hit)
      rw [receive,ok]
      rfl
    · intro got
      obtain ⟨i,log,eq,ran⟩ := IteratorPass.boxed got
      exact ⟨i,log,eq,execution_iff.mpr ran⟩

theorem isolated {u : Memory} {w : V} (x : Acquire h r v t) (y : Acquire h r w u) :
    v = w ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((acquire_iff.mp x).symm.trans (acquire_iff.mp y)))

end JsProof.JSCert.Registered.IteratorBorrow
