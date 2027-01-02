import JModelIteratorLiveReplace
import JModelIteratorFromApply

/-!
A wrapper request first checks its actual method slot. The next branch uses the cached function with no arguments. The return branch performs an ordinary read on the current receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open IteratorObserved (property_iff data_iff)
open IteratorFrom (property)
open IteratorLive (Performed)

def Access (fixed : Bool) (s : IteratorLive.State) (q : Request) :=
  Field fixed (IteratorLive.call s.receiver s.table) s.heap s.handle.id (property q)
    (.object (IteratorFrom.fn q))

def Perform (fixed : Bool) (s : IteratorLive.State) (q : Request) (out : Response) :=
  Access fixed s q ∧
    Ends (IteratorWrapper.invoke (IteratorLive.hooks s.receiver s.table) root s.handle.slot q)
      s.heap out.1 out.2 ∧ (data out.2).invalid = false

theorem perform_iff : Perform false s q out ↔ Performed s q out :=
  and_congr property_iff (and_congr IteratorWrapper.invoke_iff Iff.rfl)

theorem perform_checked (args : List V) :
    Perform true s q out ↔ IteratorLive.perform s q args = some out := by
  constructor
  · rintro ⟨hit,ran,valid⟩
    rw [relation,Flow.Linear.runs_iff,IteratorWrapper.invoke_eq] at ran
    rw [IteratorLive.perform,decide_eq_true (data_iff.mp hit),ran]
    change (guard ((!(data out.2).invalid) = true) >>= fun _ : Unit => some out) = _
    rw [valid]
    rfl
  · intro ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨reply,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨data_iff.mpr (of_decide_eq_true (guarded hit)),
      Flow.Linear.trace_iff.mpr ((IteratorWrapper.invoke_eq _ _ _ _ _).trans ran),
      IteratorTrace.false_of_guard valid⟩

theorem performed (ok : Perform true s q out) : Perform false s q out :=
  ⟨IteratorObserved.weaken ok.1,ok.2⟩

theorem next {r : Iteration.Record} (slot : s.handle.slot = some r)
    (ok : Perform fixed s .next out) :
    out = Keyed.Constructor.call (IteratorLive.hooks s.receiver s.table)
      s.heap r.iterator [] r.method := by
  have ran := IteratorWrapper.invoke_iff.mp ok.2.1
  change Iteration.From.Applied _ _ _ _ _ out at ran
  rw [slot] at ran
  cases ran
  rfl

theorem leave {r : Iteration.Record} (slot : s.handle.slot = some r)
    (ok : Perform fixed s .leave out) :
    ∃ got : Response, Ends (IteratorProperty.load (IteratorLive.call s.receiver s.table) r.iterator
      Assignment.Closing.returnKey) s.heap got.1 got.2 ∧
      out = Iteration.From.afterReturn (IteratorLive.hooks s.receiver s.table) root r.iterator got := by
  have ran := IteratorWrapper.invoke_iff.mp ok.2.1
  change Iteration.From.Applied _ _ _ _ _ out at ran
  rw [slot] at ran
  cases ran with
  | leave hit => exact ⟨_,IteratorProperty.loaded.mpr hit,rfl⟩

end JsProof.JSCert.Registered.IteratorReplacement
