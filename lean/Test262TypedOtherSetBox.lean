import Test262TypedOtherSetViews
import Test262TypedArrayWriteDefine
import ObjectExoticPrimitive

/-!
A wrapper and the poisoned input object have distinct identities. Their
number-hint conversions return the same primitive, but only the latter
increments the source counter. The typed receiver path invokes its own
DefineOwnProperty and checks the observed value by decoding the new bytes.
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

def tracked := Objects.Value.object firstId
def boxed := Objects.Value.object secondId

-- Project the two pristine valueOf methods to distinct call identities.
def methods (big : Bool) : Conversion.Operations Nat where
  get h i k := do
    guard (i = firstId ∨ i = secondId)
    if k = .symbol 0 then return (.normal .undef,h)
    guard (k = Conversion.valueOfKey)
    return (.normal (.object (if i = firstId then 0 else 1)),h)
  callable _ v := decide (v = .object 0 ∨ v = .object 1)
  call h m self args := do
    guard (args = [])
    if m = .object 0 ∧ self = tracked then
      return (.normal (.primitive (unbox big)),{h with extra := h.extra + 1})
    guard (m = .object 1 ∧ self = boxed)
    return (.normal (.primitive (unbox big)),h)

def cast (big : Bool) : TypedArrayWrite.Primitive Nat := fun i state => do
  let (.normal (.primitive x),heap) ←
    Conversion.Exotic.fromObject (methods big) 0 state.heap i (.some .number) | none
  return (.normal x,{state with heap})

theorem conversions (big : Bool) (h : Heap Nat) :
    Conversion.Exotic.FromObject (methods big) 0 h firstId (.some .number)
      (.normal (.primitive (unbox big)),{h with extra := h.extra+1}) ∧
    Conversion.Exotic.FromObject (methods big) 0 h secondId (.some .number)
      (.normal (.primitive (unbox big)),h) :=
  ⟨Conversion.Exotic.fromObject_iff.mp rfl,Conversion.Exotic.fromObject_iff.mp rfl⟩

def typed (c : Layout) (big : Bool) (k : Index) : Receiver (State Nat) where
  own s := (c.snapshot s).descriptor k.number
  define s d := do
    let (.normal result,t) ← TypedArrayWrite.defineAt (cast big) c s k.number d | none
    return (result,t)

def load (a : Snapshot) (calls : Nat) := fromHeap a ⟨[],calls⟩

theorem outside {a : Snapshot} {k : Index} (absent : a.descriptor k.number = none)
    (calls : Nat) (big : Bool) :
    perform (typed (fromView a) big k) (load a calls) tracked .create =
      some (false,load a calls) := by
  have no : TypedArrayWrite.defineAt (cast big) (fromView a) (load a calls) k.number (create tracked)
      = some (.normal false,load a calls) :=
    TypedArrayWrite.defineAt_iff.mpr (.invalid (TypedArrayIndex.absent_iff.mp absent))
  change (do
    let (.normal result,t) ← TypedArrayWrite.defineAt (cast big) (fromView a)
      (load a calls) k.number (create tracked) | none
    return (result,t)) = _
  rw [no]
  rfl

theorem inside {a : Snapshot} {k : Index} {d : Datum} {big : Bool} {i : Nat}
    (valid : Valid a.record k.number i) (converted : Converts a.record.view.element (unbox big) d)
    (calls : Nat) :
    ∃ s, perform (typed (fromView a) big k) (load a calls) boxed .update = some (true,s) ∧
      s.heap.extra = calls ∧
      ((fromView a).snapshot s).descriptor k.number = some (.fresh (.primitive d)) := by
  cases converted with
  | @primitive raw word flagged conversion encoded decode =>
    let c := fromView a
    let t := load a calls
    let s := TypedArrayWrite.write c t i word
    have changed : TypedArrayWrite.defineAt (cast big) c t k.number (update boxed)
        = some (.normal true,s) :=
      TypedArrayWrite.defineAt_iff.mpr
        (.value valid (TypedArrayWrite.eligible_iff.mp rfl) rfl
          (.done (.scalar (d:=unbox big) (t:=t) rfl conversion) (.hit valid encoded)))
    refine ⟨s,?_,rfl,TypedArrayIndex.descriptor_iff.mpr ⟨i,valid,?_⟩⟩
    · change (do
        let (.normal result,t') ← TypedArrayWrite.defineAt (cast big) c t k.number (update boxed) | none
        return (result,t')) = _
      rw [changed]
      rfl
    · have fits : word < 256^(a.span i).width := by
        change word < 256^a.record.view.element.bytes
        rw [← (TypedArrayResize.codec a.record.view.element).1]
        exact (DataViews.Format.encoded encoded).1
      change _ = Descriptor.fresh ((TypedArrayResize.format a.record.view.element).decode
        ((a.span i).read ((a.span i).write word a.bytes)))
      rw [DataViews.Span.roundtrip _ _ _ fits,decode]
end JsProof.Test262.TypedOtherSet
