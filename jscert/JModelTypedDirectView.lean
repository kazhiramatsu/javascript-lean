import JModelAsyncMachine
import Test262TypedArrayDirectEffects
import FlowTypedStorageRead
import FlowTypedReceiverPath

/-!
Resolve explicit and inherited receivers before forwarding a numeric
store. The getter uses the same post-store heap. For the resizable view
track the actual length at conversion and at the subsequent read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedDirectView
open Test262 Objects Objects.TypedArrays
open Test262.TypedArrayDirectWrite
open TypedArrayStates (target targetId)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open TypedReceiver (through indexed send_iff)
variable {f : Forward} {p : Growth} {le : Bool}

def Forwarded (p : Forward) (le : Bool) :=
  let c := layout .int32 p.count le
  let s := TypedArrayDirectWrite.empty .int32 p.count p.receiver.heap
  Validated .int32 p.count ∧ ∃ t,
    Ends (through c p.key (indexed (counter p.returned) poison c p.key (.object 2)
      p.receiver.value) 2 p.receiver.base) s (.normal true) t ∧
    t.heap.extra = p.calls ∧
    match p.readKey with
    | none => True
    | some k => Ends (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch poison) 1 k (.object 1) 1)
        t.heap (.normal (.object 2)) t.heap

theorem getter {h : Heap Nat} {k : Key} :
    Ends (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch poison) 1 k (.object 1) 1)
      h (.normal (.object 2)) h ↔ Get poison h 1 k (.object 1) 1 (.normal (.object 2),h) := by
  rw [AsyncMachine.relation]
  exact (Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches poison) 1 k (.object 1) 1).trans
    Objects.get_iff.symm

theorem forwarded_iff : Forwarded f le ↔ f.Passed le := by
  refine and_congr Iff.rfl (exists_congr fun t =>
    and_congr TypedReceiver.send_iff (and_congr Iff.rfl ?_))
  cases f.readKey with
  | none => exact Iff.rfl
  | some => exact getter

theorem conversions (ok : Forwarded f le) :
    f.calls = if f.receiver.value = target then 1 else 0 :=
  Forward.calls_exact (forwarded_iff.mp ok)

def Resized (p : Growth) (le : Bool) :=
  p.Ready ∧ ∃ t, Ends
    (through (track le) p.key (indexed p.coerce poison (track le) p.key (.object 2) target)
      1 targetId) p.start (.normal true) t ∧
    ((track le).snapshot t).record.length = some p.after ∧
    TypedStorage.Read poison ((track le).snapshot t) t.heap p.readKey target 0
      (.normal (.primitive p.expected)) t.heap

theorem resized_iff : Resized p le ↔ p.Passed le :=
  and_congr Iff.rfl (exists_congr fun _ =>
    and_congr TypedReceiver.send_iff (and_congr Iff.rfl
      (TypedStorage.read_iff.trans TypedArrayIndex.fetch_iff)))

theorem lengths (ok : Resized p le) :
    p.before = p.initial ∧ p.after = p.request :=
  Growth.lengths (resized_iff.mp ok)

end JsProof.JSCert.Registered.TypedDirectView
