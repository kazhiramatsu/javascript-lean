import ObjectDateHint
import ObjectDateCallNow
import Test262DateJSONRealm
import Test262Assert
import Test262IntrinsicOwnMaterialize

/-! Ordinary realm with an observable name on Date's well-known method,
and a separate reference to Object.getOwnPropertyDescriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)
open IntrinsicOwn (HasSlot Reads)

abbrev H := Heap Unit

def named := fn.put (key "name") (.data (str "[Symbol.toPrimitive]") false false true)

def objectCtor := DateJSONRealm.put (DateJSONRealm.put fn "defineProperty" 13)
  "getOwnPropertyDescriptor" 20

def initial := ((DateJSONRealm.world () [fn]).heap.setNode 9 named).setNode 12 objectCtor

def hook : Descriptor := .data (.object 9) false false true

structure Captured (h : H) : Prop where
  loaded : DateHintRealm.Captured h
  call : DateHintRealm.Loaded h
  named : HasSlot h 9 (key "name") (.data (str "[Symbol.toPrimitive]") false false true)
  descriptor : HasSlot h 1 (.symbol symbol) hook
  reader : Reads h 12 (key "getOwnPropertyDescriptor") (.object 20)
  readerFn : h.node 20 = some fn

theorem captured : Captured initial :=
  ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,rfl⟩,
    ⟨rfl,fun _ => get_iff.mpr rfl⟩,⟨named,rfl,rfl⟩,⟨DateJSONRealm.proto,rfl,rfl⟩,
    fun _ => get_iff.mpr rfl,rfl⟩

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

def own (h : H) (i : ObjectId) (k : Key) : Option V := do
  let o ← h.node i
  let .data v .. ← o.own k | none
  return v

theorem ownRead {h i k v} (yes : own h i k = some v) : Reads h i k v := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp yes
  obtain ⟨d,slot,rest⟩ := Assign.bind_some_iff.mp rest
  cases d <;> cases rest
  exact fun _ => ⟨_,Search.own node slot,.data⟩

theorem guarded {p : Prop} [dec : Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  cases dec with
  | isTrue b => exact b
  | isFalse _ => cases h

def required (h : H) (i : ObjectId) (k : Key) (v : V) := decide (own h i k = some v)

theorem requiredRead {h i k v} (ok : required h i k v = true) : Reads h i k v :=
  ownRead (of_decide_eq_true ok)

def same (x y : Datum) := Harness.accepts (some true) x y

theorem sameResult {x y} (h : same x y = true) :
    Harness.Returns (some true) x y := (Harness.accepts_iff _ _ _).mp h

end JsProof.Test262.DateHintMutable
