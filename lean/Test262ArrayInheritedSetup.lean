import Test262ArrayInheritedConstruct

/-!
Own data, a missing own slot with an inherited property, and a
literal element shadowing an Array.prototype property are different
heap paths. Preserve object identity for both the callback and the
resulting array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
def Shared.value : Shared → V
  | .fresh => .object expected
  | .text s => .primitive (.text s)

def sharedKey := key "kValue"
def resultKey := key "testResult"

def Program.globals (p : Program) : Object :=
  let g := variableSlot (variableSlot plain sharedKey p.shared.value) (key "callbackfn") (.object mapFn)
  match p.fn.answer with
  | .save b => variableSlot g resultKey (flag b)
  | _ => g

def indexed (i : Nat) (v : V) := plain.put (indexKey i) (.fresh v)
def sized (i n : Nat) (v : V) := (indexed i v).put lengthKey (.fresh (num n))

def Shape.holder (v : V) : Shape → Object
  | .own i n | .inherited i n false => sized i n v
  | .inherited i _ true => indexed i v
  | .listed _ => Arrays.build (some arrayProto) 1 [some v]

def Shape.prototypeWrite (h : Memory) (d : Datum) : Option Memory := do
  let o ← h.node arrayProto
  let (n,w) ← Arrays.lengthOf o
  let (true,z) := Arrays.writeElement o n w (indexKey 0) (.primitive d) | none
  return h.setNode arrayProto z

def Program.start (p : Program) : Memory := base p.method (p.shape.holder p.shared.value) p.globals

def Program.setup (p : Program) : Option Pair := do
  match p.shape with
  | .own .. | .listed none => return (source,p.start)
  | .listed (some d) => return (source,← Shape.prototypeWrite p.start d)
  | .inherited _ n override => spawn p.start (if override then some (num n) else none)

def Shape.schedule : Shape → List Nat
  | .listed .. => [0]
  | .own i n | .inherited i n _ => if i < n then [i] else []

def Shape.direct : Shape → Bool
  | .listed .. => true
  | _ => false

def lookup (m : Method) (direct : Bool) (i : ObjectId) (h : Memory) : Bool :=
  if direct then available m h i else
    checkedField h arrayCtor (key "prototype") (.object arrayProto) &&
      available m h arrayProto && checkedField h methodId (key "call") (.object callId)

theorem listed (v : V) (shadow) :
    Arrays.literal (some arrayProto) [some v] = some ((Shape.listed shadow).holder v) ∧
    ((Shape.listed shadow).holder v).own (indexKey 0) = some (.fresh v) := ⟨rfl,rfl⟩

theorem written {h t d} (ok : Shape.prototypeWrite h d = some t) :
    ∃ o n w z, h.node arrayProto = some o ∧ Arrays.lengthOf o = some (n,w) ∧
      Arrays.writeElement o n w (indexKey 0) (.primitive d) = (true,z) ∧
      t = h.setNode arrayProto z := by
  obtain ⟨o,hit,rest⟩ := unpack ok
  obtain ⟨⟨n,w⟩,len,last⟩ := unpack rest
  dsimp only at last
  cases actual : Arrays.writeElement o n w (indexKey 0) (.primitive d) with
  | mk flag z =>
    cases flag <;> rw [actual] at last <;> cases last
    exact ⟨o,n,w,z,hit,len,actual,rfl⟩

theorem own_slot (i n : Nat) (v : V) (small : i < Arrays.maxLength) :
    (sized i n v).own (indexKey i) = some (.fresh v) := by
  rw [sized,Object.own_put_other _ (Arrays.indexKey_not_length small),indexed,Object.own_put]

theorem inherited_slot {i n : Nat} (v : V) (small : i < Arrays.maxLength) (onChild : Bool) :
    ((Shape.inherited i n onChild).holder v).own (indexKey i) = some (.fresh v) := by
  cases onChild with
  | false => exact own_slot i n v small
  | true => exact Object.own_put ..
theorem own_beats_parent {h : Memory} {v : V} {shadow}
    (node : h.node source = some ((Shape.listed shadow).holder v))
    (calls : Calls State) :
    Get calls h source (indexKey 0) (.object source) h.nodes.length (.normal v,h) := by
  have found := (Search.own (n:=0) node (listed v shadow).2).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le source) (Heap.node_lt node))
  exact ⟨_,found,.data⟩

theorem inherited_read {h : Memory} {child parent key desc w e c value}
    (node : h.node child = some desc)
    (own : desc.own key = none) (chain : desc.prototype = some source)
    (present : h.node source = some parent) (data : parent.own key = some (.data value w e c))
    (calls : Calls State) :
    Get calls h child key (.object child) h.nodes.length (.normal value,h) := by
  have found := (Search.parent node own chain (Search.own (n:=0) present data)).mono
    (Nat.le_trans (by decide : 2 ≤ source+1) (Heap.node_lt present))
  exact ⟨_,found,.data⟩

end JsProof.Test262.ArrayInherited
