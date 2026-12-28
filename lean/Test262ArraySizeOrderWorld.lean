import Test262ArraySizeOrderSyntax

/-!
The closure is allocated once. Each experiment reassigns the
captured array and either resets the counter or installs a fresh log.
Earlier arrays remain allocated after reassignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def root := 0
def proto := 1
def source := 2
def callback := 3
def rangeProto := 4
def writableDesc := 5
def lockDesc := 6
def pushFn := 7
def rangeCtor := 8
def symbol := 9
def global := 10

def currentKey := Key.symbol Symbols.Constant.toPrimitive.id
def object : Object := {prototype:=some root}

structure State where
  receiver : ObjectId := 0
  log : ObjectId := 0
  count : Number := .posZero

abbrev Memory := Heap State

def arrayProto := (Arrays.build (some root) 0 []).put (key "push")
  (.data (.object pushFn) true false true)

def requestDesc :=
  ArraySize.putField (ArraySize.putField object .value (.object source))
    .writable (.primitive (.flag true))

def symbolObj := object.put (key "toPrimitive")
  (.data (.symbol Symbols.Constant.toPrimitive.id) false false false)

def globalObj := object.put (key "Symbol") (.data (.object symbol) true false true)

def context (rhs : Object) : Memory :=
  ⟨[{},arrayProto,rhs,object,ArraySize.localProto rangeCtor,
    requestDesc,ArraySize.lockAttr.desc,object,object,symbolObj,globalObj],{}⟩

def Method.property : Method → Key
  | .exotic _ => currentKey
  | .ordinary .. => Conversion.valueOfKey

def initial (m : Method) :=
  context (object.put m.property (.fresh (.object callback)))

theorem installed (n : Number) (call : Calls State) :
    Get call (context object) global (key "Symbol") (.object global) 1
      (.normal (.object symbol),context object) ∧
    Get call (context object) symbol (key "toPrimitive") (.object symbol) 1
      (.normal (.symbol Symbols.Constant.toPrimitive.id),context object) ∧
    Set call (context object) source currentKey (.object callback) (.object source) 2
      (.normal true,initial (.exotic n)) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl⟩

theorem property (m : Method) (call : Calls State) :
    Get call (initial m) source m.property (.object source) 1
      (.normal (.object callback),initial m) := by
  cases m <;> exact get_iff.mpr rfl

def slots (xs : Items) := xs.map (Option.map Value.primitive)

def reset (e : Example) (h : Memory) : Option Memory := do
  let arr ← literalArray
  let (i,t) := h.allocate arr
  match e.check with
  | .calls n _ => return {t with extra:={t.extra with receiver:=i,count:=n}}
  | .hints _ =>
    let (log,u) := t.allocate (Arrays.build (some proto) 0 [])
    return {u with extra:={u.extra with receiver:=i,log}}
where literalArray := Arrays.literal (some proto) (slots e.items)

theorem reset_fresh {e h t} (ok : reset e h = some t) :
    t.extra.receiver = h.nodes.length ∧ h.node t.extra.receiver = none ∧
    ∃ o, Arrays.literal (some proto) (slots e.items) = some o ∧
      t.node t.extra.receiver = some o ∧
      (∀ i prior, h.node i = some prior → t.node i = some prior) := by
  obtain ⟨o,lit,done⟩ := unpack ok
  cases seen : e.check with
  | calls n expected =>
    rw [seen] at done
    cases done
    exact ⟨rfl,h.allocate_fresh o,o,lit,h.node_allocate o,
      fun _ _ hit => Heap.allocate_preserves hit _⟩
  | hints xs =>
    rw [seen] at done
    cases done
    let empty := Arrays.build (some proto) 0 []
    exact ⟨rfl,h.allocate_fresh o,o,lit,Heap.allocate_preserves (h.node_allocate o) empty,
      fun _ _ hit => Heap.allocate_preserves (Heap.allocate_preserves hit o) empty⟩
end JsProof.Test262.ArraySizeOrder
