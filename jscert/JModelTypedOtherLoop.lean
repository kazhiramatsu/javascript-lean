import JModelTypedOtherReceipt
import FlowProfileAgreement

/-!
A temporary accessor is installed and removed around each tested index.
The forEach VM records the callback events in the dense source order.
Every receiver trial is certified separately, including non-loop cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedOtherLoop
open Test262 Objects Test262.TypedOtherSet
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedOtherReceipt (At at_iff)
open ArrayCallback.Dense (ops request events)
variable {e : Element} {le big : Bool} {k : TypedOtherSet.Index}
  {idx : Option TypedOtherSet.Index} {ts : List Trial} {count : Nat}

def Temporary (k : TypedOtherSet.Index) :=
  Ends (ImmutableMachine.put fun o => Properties.define o k.key (Properties.Fields.full poison))
    {} () (poisoned k) ∧ (poisoned k).own k.key = some poison ∧
  Ends (.action (fun h => Deletion.remove h 0 k.key) "remove temporary hook")
    (Heap.mk [poisoned k] ()) (.normal true) ⟨[{}],()⟩

theorem bracket_iff : Temporary k ↔ Bracket k :=
  and_congr ImmutableMachine.update (and_congr Iff.rfl ImmutableMachine.action)

def Batch (e : Element) (le big : Bool) (idx : Option TypedOtherSet.Index) :
    List Trial → Nat → Prop
  | [],last => last = 0
  | t::rest,last => At e le big idx t ∧ Batch e le big idx rest last

theorem batch_iff : Batch e le big idx ts count ↔ Executes e le big idx ts 0 count := by
  induction ts with
  | nil =>
    rw [Batch]
    exact ⟨fun eq => eq.symm ▸ .nil,fun h => by cases h; rfl⟩
  | cons t rest ih =>
    rw [Batch,at_iff,ih]
    exact ⟨fun ⟨one,tail⟩ => .next one tail,
      fun h => by cases h with | next one tail => exact ⟨one,tail⟩⟩

def Loop (e : Element) (le big : Bool) (ts : List Trial) :=
  let op := ops loopCaller 1 (succeeds big ts)
  Flow.Runs (Flow.Callback.Profile.machine op) (Flow.Callback.Profile.execute op (request 0 1))
    ⟨loopHeap,[]⟩ (Flow.Observation.exit id (.normal .undef))
      ⟨loopHeap,(events 0 1 0 values).reverse⟩ ∧
  ∀ i ∈ indices, Temporary i ∧ Batch e le big (some i) ts 0

theorem loop_iff : Loop e le big ts ↔ TypedOtherSet.Loop e le big ts := by
  refine and_congr ?_ (forall_congr' fun _ => forall_congr' fun _ => and_congr bracket_iff batch_iff)
  exact Flow.Callback.Profile.executes_iff (tr := ⟨.normal .undef,loopHeap,events 0 1 0 values⟩)

def Body (p : TypedOtherSet.Program) (le : Bool) (e : Element) :=
  (if p.loop then Loop e le p.big p.cases
   else Temporary .zero ∧ Batch e le p.big none p.cases 0) ∧
  Batch e le p.big none p.outside p.calls

theorem body_iff : Body p le e ↔ TypedOtherSet.Body p le e := by
  rw [Body,TypedOtherSet.Body]
  refine and_congr ?_ batch_iff
  cases p.loop with
  | true => exact loop_iff
  | false => exact and_congr bracket_iff batch_iff

theorem no_valueOf (done : Body p le e) : p.calls = 0 :=
  (batch_iff.mp done.2).no_valueOf

end JsProof.JSCert.Registered.TypedOtherLoop
