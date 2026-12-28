import Test262TypedSetSlotsDispatch

/-!
Install an accessor on the abstract and concrete prototypes and on
instances. Reinstalling the very same getter succeeds on later visits
even after creating a non-configurable concrete prototype property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

def field (byte : Bool) := if byte then "byteOffset" else "length"
def name (byte : Bool) := key (field byte)
def group (byte : Bool) := parentNode .prototype (.named (field byte))
def concrete (e : Element) (byte : Bool) := holderNode e .prototype (.named (field byte))
def desc : Fields := {getter:=some (some 512)}
def held (o : Object) (byte : Bool) := o.put (name byte) desc.complete

def current (byte : Bool) :=
  (group byte).put (name byte) (.accessor (some 512) none false true)

def counted (answer : Nat) : Calls Nat :=
  fun _ _ _ h => (.normal (num answer),{h with extra:=h.extra+1})

def control (e : Element) (byte : Bool) (n : Nat) : Heap Nat :=
  ⟨[held (ownBase e) byte],n⟩

structure Installation (e : Element) (byte : Bool) (answer : Nat) : Prop where
  ordinary : TypedArrayIndex.Classified (name byte) .ordinary
  common : Applied (group byte) (name byte) desc (current byte)
  first : Applied (concrete e byte) (name byte) desc (held (concrete e byte) byte)
  repeatable : Applied (held (concrete e byte) byte) (name byte) desc (held (concrete e byte) byte)
  instanceSite : Applied (ownBase e) (name byte) desc (held (ownBase e) byte)
  reachable : ∀ n, Get (counted answer) (control e byte n) 0 (name byte) (.object 0) 1
    (.normal (num answer),control e byte (n+1))
  unchanged : ∀ o t, Applied o (name byte) desc t → t.prototype = o.prototype ∧
    t.own (key "set") = o.own (key "set") ∧ t.own (key "buffer") = o.own (key "buffer")

theorem installation (e : Element) (byte : Bool) (answer : Nat) :
    Installation e byte answer := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases byte <;> exact TypedArrayIndex.classified_iff.mp rfl
  · cases byte <;> exact Properties.define_iff.mp rfl
  · cases byte <;> exact Properties.define_iff.mp rfl
  · cases byte <;> exact Properties.define_iff.mp rfl
  · cases byte <;> exact Properties.define_iff.mp rfl
  · intro n
    cases byte <;> exact get_iff.mpr rfl
  intro o t applied
  exact ⟨applied.frame.1,applied.frame.2.2 _ (by cases byte <;> decide),
    applied.frame.2.2 _ (by cases byte <;> decide)⟩
end JsProof.Test262.TypedSetSlots
