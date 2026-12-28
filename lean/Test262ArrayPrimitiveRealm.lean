import Test262ArrayPrimitiveRead

/-!
A fresh trial projects away the old x and object bindings.
All callbacks here are closed. Their only observable result is the
returned or thrown value. A private event list records dispatch order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

inductive Call where
  | inheritedNumber | inheritedString | number | string
  deriving Repr, DecidableEq

abbrev EventLog := List Call
abbrev Memory := Heap EventLog
abbrev Answer := Outcome EventLog V

def objectProto := 0
def arrayProto := 1
def receiver := 2
def objectId := 3
def inheritedNumber := 4
def inheritedString := 5
def valueFn := 6
def stringFn := 7
def rangeProto := 8

def empty : Object := {prototype:=some objectProto}
def root := (({} : Object).put Conversion.valueOfKey
  (.data (.object inheritedNumber) true false true)).put Conversion.toStringKey
    (.data (.object inheritedString) true false true)

def install (o : Object) (slot : Option Body) (k : Key) (fn : ObjectId) : Object :=
  if slot.isSome then o.put k (.fresh (.object fn)) else o

def Methods.literal (m : Methods) : Object :=
  install (install empty m.value Conversion.valueOfKey valueFn)
    m.string Conversion.toStringKey stringFn

def initial (m : Methods) : Memory :=
  ⟨[root,Arrays.build (some objectProto) 0 [],Arrays.build (some arrayProto) 0 [],
    m.literal,empty,empty,empty,empty,empty],[]⟩

def record (c : Call) (h : Memory) : Memory := {h with extra:=h.extra ++ [c]}

def Body.reply (h : Memory) : Body → Answer
  | .nat n => (.normal (num n),h)
  | .object =>
    let (i,t) := h.allocate empty
    (.normal (.object i),t)
  | .fail msg => (.throwValue (.primitive (.text msg)),h)

theorem object_fresh (h : Memory) :
    ∃ i t, Body.reply h .object = (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some empty ∧
      (∀ j o, h.node j = some o → t.node j = some o) :=
  ⟨_,_,rfl,h.allocate_fresh empty,h.node_allocate empty,
   fun _ _ hit => Heap.allocate_preserves hit _⟩

def tags : Tagging.Operations EventLog where
  realm := ⟨objectProto,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ i => decide (i = receiver ∨ i = arrayProto),fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get ArraySize.inert h i k v h.nodes.length

def dispatch (m : Methods) (h : Memory) (fn : V) : Option Answer :=
  if fn = .object valueFn then m.value.map (Body.reply (record .number h))
  else if fn = .object stringFn then m.string.map (Body.reply (record .string h))
  else if fn = .object inheritedNumber then some (.normal (.object objectId),record .inheritedNumber h)
  else if fn = .object inheritedString then Tagging.run tags (record .inheritedString h) (.object objectId)
  else none

def conversion (m : Methods) : Conversion.Operations EventLog where
  get h i k := Objects.get ArraySize.inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object valueFn ∨ v = .object stringFn ∨
    v = .object inheritedNumber ∨ v = .object inheritedString)
  call h fn self args := if self = .object objectId ∧ args = [] then dispatch m h fn else none

theorem inherited_tag {m : Methods} {h : Memory} {out : Answer}
    (ok : (conversion m).call h (.object inheritedString) (.object objectId) [] = some out) :
    Tagging.Describes tags (record .inheritedString h) (.object objectId) out :=
  Tagging.sound ok

theorem inherited_value (m : Methods) (h : Memory) :
    (conversion m).call h (.object inheritedNumber) (.object objectId) [] =
      some (.normal (.object objectId),record .inheritedNumber h) := rfl

theorem dispatch_receiver {m h fn self args out}
    (ok : (conversion m).call h fn self args = some out) :
    self = .object objectId ∧ args = [] := by
  change (if self = .object objectId ∧ args = [] then dispatch m h fn else none) = _ at ok
  split at ok
  · assumption
  · cases ok
end JsProof.Test262.ArrayPrimitive
