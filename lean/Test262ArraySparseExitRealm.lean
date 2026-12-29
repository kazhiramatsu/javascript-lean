import Test262ArraySparseExitSyntax
import ObjectArraySparseExit
import Test262ArrayReserveSizes
import ObjectDelete
import ObjectIteratorIndexedData

/-!
A Stop instance has a dedicated prototype and fresh identity. The other
getter cannot simulate it. The borrowed methods operate on an ordinary
object whose own numeric keys may exceed the array-index range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

structure State where
  log : List Text := []
  length : Option Nat := none
  receiver : ObjectId
  raised : Option ObjectId := none
  deriving Repr, Lean.ToExpr

abbrev Memory := Heap State
def root := 0
def src := 1
def proxy := 2
def handler := 3
def getter := 4
def poison := 5
def stopProto := 6
def errorProto := 7
def ctor := 8
def functionId := 9
def arrayProto := 10
def callId := 11
def functionProto := 12
def trapStart := 13

def plain : Object := {prototype := some root}

def Field.descriptor : Field → Descriptor
  | .data s => .fresh (.primitive (.text s))
  | .getter => .accessor (some ArraySparseExit.getter) none true true
  | .poison _ => .accessor (some ArraySparseExit.poison) none true true

def properties (s : Start) (n : Number) : Object :=
  let o := s.fields.foldl (fun acc p => acc.put p.1 p.2.descriptor) plain
  o.put lengthKey (.fresh (.primitive (.number n)))

def Method.name : Method → String
  | .prepend => "unshift"
  | .flip => "reverse"

def realm (s : Start) (n : Number) (i : Nat) (traps : Object) (functions : List Object) : Memory :=
  let method := {plain with prototype := some functionProto}
  let a := plain.put (key s.method.name) (.data (.object functionId) true false true)
  let f := plain.put (key "call") (.data (.object callId) true false true)
  let c := method.put (key "prototype") (.data (.object stopProto) true false false)
  let p := plain.put (key "constructor") (.data (.object ctor) true false true)
  ⟨[{},properties s n,plain,traps,method,method,p,plain,c,method,a,method,f] ++ functions,
    {receiver:=i}⟩

theorem prepared (s : Start) (n i t fs) :
    let h := realm s n i t fs
    h.node src = some (properties s n) ∧
    h.node handler = some t ∧
    h.extra.receiver = i ∧ h.extra.raised = none ∧ h.extra.log = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def exception (p : Nat) (h : Memory) : V × Memory :=
  let (i,t) := h.allocate {prototype:=some p}
  (.object i,{t with extra := {t.extra with raised:=some i}})

def throwAt {α : Type} (p : Nat) (h : Memory) : Outcome State α :=
  let (e,t) := exception p h
  (.throwValue e,t)

def invoke : Calls State := fun f self args h =>
  if self = .object h.extra.receiver ∧ args = [] then
    if f = getter then throwAt stopProto h
    else if f = poison then throwAt errorProto h
    else (.typeError,h)
  else (.typeError,h)

theorem fresh (p : Nat) (h : Memory) :
    ∃ i, (exception p h).1 = .object i ∧ h.node i = none ∧
      (exception p h).2.node i = some {prototype:=some p} ∧
      (exception p h).2.extra.raised = some i ∧ (exception p h).2.extra.log = h.extra.log ∧
      ∀ j o, h.node j = some o → (exception p h).2.node j = some o :=
  ⟨_,rfl,h.allocate_fresh {prototype:=some p},h.node_allocate _,rfl,rfl,
    fun _ _ hit => Heap.allocate_preserves hit _⟩

theorem receiver (h : Memory) (i : Nat) :
    invoke getter (.object i) [] h = throwAt stopProto h ↔ i = h.extra.receiver := by
  by_cases ok : i = h.extra.receiver
  · exact ⟨fun _ => ok,fun _ => by rw [invoke,ite_eq_left ⟨congrArg Objects.Value.object ok,rfl⟩];rfl⟩
  · have no : ¬ (Objects.Value.object i = .object h.extra.receiver ∧ ([] : List V) = []) :=
      fun eq => ok (Objects.Value.object.inj eq.1)
    rw [invoke,ite_eq_right no]
    exact ⟨fun h => (by cases h),fun eq => False.elim (ok eq)⟩

def convert (h : Memory) : V → Option (Outcome State ArraySearch.Offset)
  | .primitive (.number x) => some (.normal (truncate x),h)
  | _ => none

def enforce (out : Outcome State Bool) :=
  Outcome.map (fun _ => ()) (Deletion.enforce true out)

def direct : ArrayEdit.Ops State where
  base := ArraySearch.ordinary invoke (fun _ _ => none) convert
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put := fun h i k v => (Objects.set invoke h i k v (.object i) h.nodes.length).map enforce
  erase := fun h i k => (Deletion.remove h i k).map enforce

def ops (edit : ArrayEdit.Ops State) : ArrayRange.Ops State where
  edit := edit
  fresh := fun _ _ => none
  rangeError := exception errorProto

end JsProof.Test262.ArraySparseExit
