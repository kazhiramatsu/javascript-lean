import Test262TypedOtherSetRead
import Test262TypedOtherSetProperty
import Test262TypedOtherSetTyped
import ObjectDelete

/-!
Sequential trials preserve the counter at zero. A trial initializes both
objects before doing any operation. The installed throwing getter and
setter are unreachable after classification. Their configurable own
property is removed without reading either callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

def poison := Descriptor.accessor (some 4) (some 5) false true
def poisoned (k : Index) := ({} : Object).put k.key poison

def Bracket (k : Index) : Prop :=
  Properties.define {} k.key (Fields.full poison) = some (poisoned k) ∧
  (poisoned k).own k.key = some poison ∧
  Deletion.remove (Heap.mk [poisoned k] ()) 0 k.key = some (.normal true,⟨[{}],()⟩)

theorem bracket (k : Index) : Bracket k := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

def Trial.accepts (big : Bool) (current : Option Index) (t : Trial) : Bool :=
  let k := t.indexed current
  decide (t.hit k = t.present) && match t.receiver with
  | .property p => localCheck big t k p
  | .typed two => viewCheck big t k two

def Trial.effect (e : Element) (le big : Bool) (current : Option Index) (t : Trial) :=
  let k := t.indexed current
  ∃ a, Produced e le (scalar big 0) (scalar big 0) t.doubled a ∧
    TargetCheck a k (scalar big 0) t.present ∧
    t.command.Holds t.command.expects t.input ∧
    match t.receiver with
    | .property p => LocalEffect a big t k p
    | .typed two => TypedEffect a e le big k two t.claim

def group (big : Bool) (steps : List Trial) (key : Option Index) :=
  steps.all (Trial.accepts big key)

inductive Executes (e : Element) (le big : Bool) (key : Option Index) :
    List Trial → Nat → Nat → Prop where
  | nil : Executes e le big key [] 0 0
  | next : t.effect e le big key → Executes e le big key rest 0 final →
      Executes e le big key (t::rest) 0 final

variable {e : Element} {le big : Bool} {idx : Option Index} {ts : List Trial}

theorem Trial.effect_of {t : Trial} (ready : Basis e big) (ok : t.accepts big idx = true) :
    t.effect e le big idx := by
  let k := t.indexed idx
  obtain ⟨present,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,made⟩ := (ready.1 t.doubled).start le
  refine ⟨a,made,?_,t.command.holds _,?_⟩
  · rw [← of_decide_eq_true present]
    exact made.checked k
  · cases recp : t.receiver with
    | property p => rw [recp] at rest;exact property_effect made rest
    | typed two => rw [recp] at rest;exact typed_effect ready made rest

theorem completed (ready : Basis e big) (ok : group big ts idx = true) :
    Executes e le big idx ts 0 0 := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (Trial.effect_of ready first) (ih later)

theorem Executes.no_valueOf {initial final : Nat}
    (run : Executes e le big idx ts initial final) : final = initial := by
  induction run with
  | nil => rfl
  | next _ _ ih => exact ih
end JsProof.Test262.TypedOtherSet
