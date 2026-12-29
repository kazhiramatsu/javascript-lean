import Test262TypedImmutableCreateRead
import ObjectTypedImmutableStatic
import Test262ProtocolSymbol
import Test262TypedImmutableGatePrepare

/-!
Each setup uses the actual iterator, length and index keys.
Constructor arguments are recorded independently of the expected
trace. The result-spy objects have disjoint identities and the
unconsumed literal remains in the iterator's queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrays.Immutable.Machine (Pending Reaches pause)
open TypedArrays.Static (Ops Context Route Frame)
open TypedArrays.Species (number)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)

def iterator := Symbols.Constant.iterator.id
def iterKey : Key := .symbol iterator
def spy (id : Nat) := Descriptor.accessor (some id) none true true

def arrayLike : Object :=
  {properties:=[(lengthKey,spy 9),(Assign.indexKey 0,spy 10),
    (iterKey,.accessor (some 8) none false false)]}

def iterable : Object := {properties:=[(iterKey,.accessor (some 11) none false false)]}
def source : Object := {properties:=[(nextKey,spy 14)]}
def result : Object := {properties:=[(doneKey,spy 19),(valueKey,spy 20)]}
def coercible (fn : Nat) : Object := {properties:=[(Conversion.valueOfKey,.fresh (.object fn))]}

def intrinsic : Object := {properties:=[
  (key "from",.data (.object 27) true false true),(key "of",.data (.object 28) true false true)]}

def concrete : Object := {prototype:=some 25}
def fn : Object := {prototype:=some 29}
def functions : Object := {properties:=[(key "call",.data (.object 30) true false true)]}

def realm : List Object :=
  [{},{},{},{},{},{},arrayLike,iterable,{},{},{},{},{},source,{},{},result,result,result,{},{},
    coercible 23,coercible 24,{},{},intrinsic,concrete,fn,fn,functions,{}]

inductive Event where
  | iterator | length | opened | capture
  | next (label : Text)
  | done (b : Bool)
  | value (s : Text)
  | construct (args : List V)
  | unexpected

structure State where
  events : List Event := []
  pending : List (ObjectId × ResultData) := []

abbrev Memory := Heap State
def point (s : State) : Memory := ⟨realm,s⟩
def log (h : Memory) (e : Event) := {h with extra:={h.extra with events:=h.extra.events ++ [e]}}

def queue (d : IteratorData) := [(16,d.first),(17,d.final),(18,d.spare)]

def value (h : Memory) (x : ResultData) : Outcome State V :=
  (.normal (.primitive (.text x.value)), log h (.value x.value))

def advance (h : Memory) : Outcome State V :=
  match h.extra.pending with
  | (i,x)::rest =>
    let t := log h (.next x.message)
    (.normal (.object i),{t with extra:={t.extra with pending:=rest}})
  | [] => (.typeError,log h .unexpected)

def invoke (d : IteratorData) : Calls State := fun id self args h =>
  match id,self,args with
  | 8,.object 6,[] => (.normal .undef,log h .iterator)
  | 9,.object 6,[] => (.normal (number 1),log h .length)
  | 11,.object 7,[] => (.normal (.object 12),log h .iterator)
  | 12,.object 7,[] => (.normal (.object 13),log h .opened)
  | 14,.object 13,[] =>
    let t := log h .capture
    (.normal (.object 15),{t with extra:={t.extra with pending:=queue d}})
  | 15,.object 13,[] => advance h
  | 19,.object 16,[] => (.normal (flag false),log h (.done false))
  | 19,.object 17,[] | 19,.object 18,[] => (.normal (flag true),log h (.done true))
  | 20,.object 16,[] => value h d.first
  | 20,.object 17,[] => value h d.final
  | 20,.object 18,[] => value h d.spare
  | _,_,_ => (.typeError,log h .unexpected)

def lengthOf (d : IteratorData) (h : Memory) (i : Nat) : Option (Outcome State Nat) := do
  let got ← get (invoke d) h i lengthKey (.object i) h.nodes.length
  got.bind fun x t => do
    let .primitive (.number n) := x | none
    return (.normal (ArraySearch.toLength (ArraySearch.truncate n)),t)

def operations (d : IteratorData) (w : World) (e : Element) : Ops State where
  hooks := ⟨invoke d,fun _ i => decide (i = 5 ∨ i = 12 ∨ i = 15)⟩
  constructor _ i := decide (i = 4)
  construct h i args := if i = 4 then
    some (.normal (.object 3),log h (.construct args)) else none
  slots _ := TypedImmutableGate.slots e 2
  load _ := w.load
  length := lengthOf d
  put _ _ _ _ := none

def via (i : ObjectId) : Context := ⟨.object 4,.from (.object i) (.object 5) .undef iterator⟩
def ofItems : Context := ⟨.object 4,.ofItems [.object 21,.object 22]⟩

theorem resolved (d : IteratorData) (s : State) :
    Get (invoke d) (point s) 26 (key "from") (.object 26) 2 (.normal (.object 27),point s) ∧
    Get (invoke d) (point s) 26 (key "of") (.object 26) 2 (.normal (.object 28),point s) ∧
    Get (invoke d) (point s) 27 (key "call") (.object 27) 2 (.normal (.object 30),point s) ∧
    Get (invoke d) (point s) 28 (key "call") (.object 28) 2 (.normal (.object 30),point s) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
end JsProof.Test262.TypedImmutableCreate
