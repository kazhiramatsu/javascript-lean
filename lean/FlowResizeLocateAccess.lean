import FlowResizeLocateHooks
import FlowResizeStableArray
import FlowResizeAtLogical

/-! The logical search implementation reads the same lengths, values
and presence bits as the byte-backed view. These pointwise laws do
not add probes to a search that has already stopped. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open IteratorLocate (Access slot)
open Objects.Iteration
abbrev methods (r : Region) (s : Buffer) (big : Bool) := hooks (plan r s) big

theorem methods_iff (r : Region) (s : Buffer) (big : Bool) :
    Flow.IndexSearch.Models machine (methods r s big) (ops r s big) :=
  models _ _

def Available (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) :=
  let p := methods r s (format e).big
  (∀ h, Trace (p.get owner lengthKey) h
    (.normal (ArrayFrom.index ((r.record e b).length.getD 0))) h) ∧
  ∀ k, k < Objects.Arrays.maxLength → ∃ x,
    Trace (ResizeStable.slot r e le k) b x b ∧
    (∀ h, Trace (p.get owner (indexKey k)) h (.normal (x.getD .undef)) h) ∧
    (∀ h, Trace (p.has owner (indexKey k)) h (.normal x.isSome) h) ∧
    ∀ h m, Trace (Flow.IndexSearch.probe p m owner k) h (.normal (slot m x)) h

theorem available_iff : Available r s e le b ↔ Access r s e le b := by
  have ok := methods_iff r s (format e).big
  constructor
  · rintro ⟨len,all⟩
    constructor
    · exact fun h => (ok.get ..).mp (Flow.VM.execution_iff.mp (len h))
    · intro h k small
      obtain ⟨x,read,get,_,_⟩ := all k small
      cases ResizeStable.slot_iff.mp read
      exact (ok.get ..).mp (Flow.VM.execution_iff.mp (get h))
    · intro h k small
      obtain ⟨x,read,_,has,_⟩ := all k small
      cases ResizeStable.slot_iff.mp read
      exact (ok.has ..).mp (Flow.VM.execution_iff.mp (has h))
    · intro h m k small
      obtain ⟨x,read,_,_,probe⟩ := all k small
      cases ResizeStable.slot_iff.mp read
      exact (Flow.IndexSearch.probe_iff ok ..).mp (Flow.VM.execution_iff.mp (probe h m))
  · intro old
    refine ⟨fun h => Flow.VM.execution_iff.mpr ((ok.get ..).mpr (old.length h)),?_⟩
    intro k small
    exact ⟨_,ResizeStable.slot_iff.mpr rfl,
      fun h => Flow.VM.execution_iff.mpr ((ok.get ..).mpr (old.get h k small)),
      fun h => Flow.VM.execution_iff.mpr ((ok.has ..).mpr (old.presence h k small)),
      fun h m => Flow.VM.execution_iff.mpr ((Flow.IndexSearch.probe_iff ok ..).mpr
        (old.search h m k small))⟩

end JsProof.Test262.ResizeLocate
