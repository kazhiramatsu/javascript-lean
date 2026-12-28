import Test262ArrayCopyRead

/-!
Fresh result arrays always use the realm's standard Array prototype.
The selected method has an actual slot and inherits call. Numeric
conversion can raise the custom exception before any allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

def numberId := 26
def speciesId := 27
def userProto := 28
def testProto := 29
def boolProto := 30
def widthObject := plain.put Conversion.valueOfKey (.fresh (.object numberId))

def prototype (m : Method) :=
  let a := IteratorCells.arrayPrototype.put (key m.text) (.data (.object methodId) true false true)
  a.put (key "push") (.data (.object pushId) true false true)

def initial (m : Method) (items other vars : Object) : Memory :=
  ⟨[{},prototype m,IteratorCells.arrayConstructor,
    IteratorCells.stringPrototype,plain,plain,plain,IteratorCells.iteratorPrototype,
    plain,plain,plain,plain,plain,plain,plain,items,other,plain,vars,widthObject,
    ArrayAt.fn,plain,plain,plain.put (key "call") (.data (.object callId) true false true),
    ArrayAt.fn,ArrayAt.fn,ArrayAt.fn,ArrayAt.fn,plain,plain,plain],{}⟩

def resolved (m : Method) (h : Memory) :=
  ArrayEdge.resolved h m.text methodId

def method (m : Method) (h : Memory) (i : ObjectId) :=
  checkedField h i (key m.text) (.object methodId)

theorem installed (m : Method) (o c g) :
    resolved m (initial m o c g) = true ∧
    (initial m o c g).node numberId = some ArrayAt.fn ∧
    (initial m o c g).node speciesId = some ArrayAt.fn := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

def raise (prototype : Nat) (h : Memory) : Reply :=
  let (e,t) := exception prototype h
  (.throwValue e,t)

def unknown (h : Memory) : Reply :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def inactive : Calls State := fun _ _ _ h => unknown h

def barrier (i getter : ObjectId) : Calls State := fun f self args h =>
  if self = .object i ∧ f = getter ∧ args = [] then raise testProto h else unknown h

inductive ConversionKind where
  | plain
  | returning (value : Datum)
  | raises

def ConversionKind.complete (h : Memory) : ConversionKind → Option Reply
  | .plain => none
  | .returning d => some (.normal (.primitive d),h)
  | .raises => some (raise userProto h)

def numbers (kind : ConversionKind) : Objects.Strings.Ops State :=
  let a := ArrayZero.numbers .array
  {a with conversion := {a.conversion with
    callable := fun _ f => decide (f = .object numberId)
    call := fun h f self args =>
      if f = .object numberId ∧ self = .object repeated ∧ args = [] then kind.complete h else none}}

def convert (kind : ConversionKind) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber (numbers kind) h v).map (Outcome.map ArraySearch.truncate)

def fresh (h : Memory) (n : Nat) : Option (Outcome State ObjectId) :=
  if n ≤ Arrays.maxLength then ArrayFrom.arrayTarget arrayProto h (some n)
  else
    let (e,t) := exception rangeProto h
    some (.throwValue e,t)

def range (kind : ConversionKind) (calls : Calls State) : ArrayRange.Ops State where
  edit :=
    { base := ArraySearch.ordinary calls
        (Assign.freshBox (fun v => match v with
          | .primitive (.flag _) => some boolProto
          | _ => none) IteratorCells.wrappers.remember)
        (convert kind)
      allocate := fun _ _ _ => none
      create := ArrayFrom.arrayDefine
      put := fun _ _ _ _ => none
      erase := fun _ _ _ => none }
  fresh := fresh
  rangeError := exception rangeProto

theorem fresh_array (h : Memory) {n} (small : n ≤ Arrays.maxLength) :
    ∃ t, fresh h n = some (.normal h.nodes.length,t) ∧ h.node h.nodes.length = none ∧
      t.node h.nodes.length = some (Arrays.build (some arrayProto) n []) := by
  refine ⟨_,?_,h.allocate_fresh (Arrays.build (some arrayProto) n []),h.node_allocate _⟩
  rw [fresh,ite_eq_left small,ArrayFrom.arrayTarget]
  exact repack (GeneratorMeta.entrust (decide_eq_true small)) rfl

theorem converted {mode h v r} (ok : convert mode h v = some r) :
    ∃ z, Objects.Strings.Coerced (numbers mode) h v .number (numbers mode).codec.asNumber z ∧
      z.map ArraySearch.truncate = r := by
  obtain ⟨z,hit,eq⟩ := Assign.map_some ok
  exact ⟨z,Objects.Strings.coerce_iff.mp hit,eq⟩

theorem custom (m : Method) (s c g) :
    let h := initial m s c g
    convert .raises h (.object repeated) = some (.throwValue (exception userProto h).1,(exception userProto h).2) ∧
      freshError (exception userProto h).2 (exception userProto h).1 rangeProto = false :=
  ⟨rfl,rfl⟩
end JsProof.Test262.ArrayCopy
