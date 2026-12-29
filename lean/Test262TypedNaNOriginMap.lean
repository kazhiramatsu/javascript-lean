import Test262TypedNaNOriginPolicy
import ObjectTypedCallback

/-!
Execute the actual typed map loop. Its callback ignores the source
value, increments the captured Number counter and returns the helper
entry at the old index. The sink records destination and input indices
separately so evaluating the wrong prefix/postfix expression cannot
pass just because its value also happens to be NaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column stock source loaded batch Cases visits
  front back Equal whole)
open TypedSpecies (outputBuffer resultId sourceBuffer)
open TypedSpeciesDefault (fresh)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Trail Event Invocation)
open TypedArrayStates (callbackId)

structure State where
  pos : Nat := 0
  pending : Option Nat := none
  writes : Column := []
  origins : List (Nat × Nat) := []

abbrev Memory := Heap State
def start : Memory := ⟨[],{}⟩

def get (_ : Memory) (i : Nat) := (atIndex (column count) i).map Objects.Value.primitive

def invoke (h : Memory) (_ : Invocation) : Option (Outcome State V) := do
  let i := h.extra.pos
  let next ← Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1)
  guard (decide (next = Number.ofNat (i+1)))
  let v ← atIndex (column count) i
  return (.normal (.primitive v),{h with extra:={h.extra with pos:=i+1,pending:=some i}})

def emit (h : Memory) (i : Nat) (v : V) : Option (Outcome State Unit) := do
  let some origin := h.extra.pending | none
  let .primitive x := v | none
  return (.normal (),{h with extra:=⟨h.extra.pos,none,x::h.extra.writes,
    (i,origin)::h.extra.origins⟩})

def machine : Plan State :=
  ⟨⟨get,invoke,emit⟩,.map,0,callbackId,none,count,resultId⟩

def event (i : Nat) : Event := ⟨i,.normal (some (.primitive nan)),
  some ⟨.object callbackId,.undef,[.primitive nan,ArrayCallback.indexValue i,.object 0]⟩⟩

def complete : Trail State :=
  ⟨.normal (.object resultId),⟨[],⟨count,none,column count,
    (List.range count).reverse.map (fun i => (i,i))⟩⟩,(List.range count).map event⟩

theorem executed : machine.run start = some complete := by kernel_rfl

structure Mapped : Prop where
  traverse : Traversal machine start machine.loop.begin 0 complete
  values : complete.heap.extra.writes.reverse = column count
  roots : complete.heap.extra.origins.reverse = (List.range count).map fun i => (i,i)
  returned : complete.result = .normal (.object resultId)

theorem mapped : Mapped :=
  ⟨(TypedArrays.Callback.checked (q:=machine) (by decide) executed).1,rfl,rfl,rfl⟩
end JsProof.Test262.TypedNaNOrigin
