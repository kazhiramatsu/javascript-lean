import Test262IteratorCopyRead

/-!
A small ordinary realm for simple sync iterator programs. The
projection keeps callable identities, accessor receivers, method
arguments, fresh Test262Error objects and local counter writes.
All aliases observed by these scripts are represented explicitly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


namespace Id
def root := 0
def proto := 1
def arrayProto := 2
def errorProto := 3
def getter := 4
def openIt := 5
def next := 6
def close := 7
def map := 8
def setter := 9
def arrayCtor := 10
def ctor := 11
def src := 12
def iter := 13
def result := 14
def mapperObject := 15
def first := 16
end Id

structure State where
  bad : Bool := false
  error : Option ObjectId := none
  count : Option Number := none
  shifted : Bool := false
  log : List (ObjectId × V × List V) := []

abbrev Memory := Heap State

def object : Object := {prototype := some Id.root}

def prototype : Constructor → Object
  | .setter => object.put lengthKey (.accessor none (some Id.setter) false false)
  | _ => object

def source : Source → Object
  | .plain len => object.put lengthKey (.fresh (ArrayFrom.index len))
  | .emptyArray => Arrays.build (some Id.arrayProto) 0 []
  | .iterable .getter => object.put iteratorKey (.accessor (some Id.getter) none false false)
  | .iterable _ => object.put iteratorKey (.fresh (.object Id.openIt))
  | .nullish _ => object

def iteratorObject (src : Source) : Object :=
  let it := object.put nextKey (.fresh (.object Id.next))
  match src with
  | .iterable (.returns true _) => it.put returnKey (.fresh (.object Id.close))
  | _ => it

def yielded : Object := object.put doneKey (.fresh (flag false))
def ended : Object := object.put doneKey (.fresh (flag true))

def resultObject : Source → Object
  | .iterable (.returns _ .poisoned) =>
    object.put valueKey (.accessor (some Id.getter) none false false)
  | _ => yielded

def initial (a : Attempt) : Memory :=
  let array := (Arrays.build (some Id.root) 0 []).put iteratorKey
    (.data (.object Id.openIt) true false true)
  ⟨[{},prototype a.ctor,array,object,object,object,object,object,object,object,object,object,
    source a.source, iteratorObject a.source, resultObject a.source,object],
    {count:=a.count.map Counter.initial}⟩

def Mapper.value : Mapper → V
  | .missing => .undef
  | .primitive v => .primitive v
  | .symbol _ => .symbol (Symbols.Constant.iterator.id+1)
  | .object => .object Id.mapperObject
  | .throwing => .object Id.map

def Attempt.context (a : Attempt) : ArrayFrom.Context where
  constructor := .object (if a.ctor = .array then Id.arrayCtor else Id.ctor)
  items := match a.source with
    | .nullish v => .primitive v
    | _ => .object Id.src
  mapper := a.mapper.value
  symbol := Symbols.Constant.iterator.id

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra := {h.extra with bad:=true}})

def exception (h : Memory) : Outcome State V :=
  let (i,t) := h.allocate {prototype:=some Id.errorProto}
  (.throwValue (.object i),{t with extra:={t.extra with error:=some i}})

def normal (h : Memory) (o : Object) : Outcome State V :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def opened (a : Attempt) (h : Memory) : Outcome State V :=
  match a.source with
  | .iterable .throwing => exception h
  | .iterable .noResult => (.normal .undef,h)
  | .iterable (.returns ..) | .emptyArray => (.normal (.object Id.iter),h)
  | _ => unsupported h

def advance (a : Attempt) (h : Memory) : Outcome State V :=
  match a.source with
  | .emptyArray | .iterable (.returns _ .done) => normal h ended
  | .iterable (.returns _ .throwing) => exception h
  | .iterable (.returns _ .poisoned) => (.normal (.object Id.result),h)
  | .iterable (.returns _ .repeatEmpty) => normal h yielded
  | .iterable (.returns _ .once) =>
    if h.extra.shifted then normal h ended
    else (.normal (.object Id.result),{h with extra:={h.extra with shifted:=true}})
  | _ => unsupported h

def returned (h : Memory) : Outcome State V :=
  match h.extra.count.bind (fun x => Compound.ArithmeticNumber.sum x (.ofNat 1)) with
  | none => unsupported h
  | some n => (.normal .undef,{h with extra:={h.extra with count:=some n}})

def invoke (a : Attempt) : Calls State := fun fn self args h =>
  let t := {h with extra:={h.extra with log:=(fn,self,args)::h.extra.log}}
  if fn = Id.getter ∨ fn = Id.map ∨ fn = Id.setter then exception t
  else if fn = Id.openIt ∧ self = .object Id.src ∧ args = [] then opened a t
  else if fn = Id.next ∧ self = .object Id.iter ∧ args = [] then advance a t
  else if fn = Id.close ∧ self = .object Id.iter ∧ args = [] then returned t
  else unsupported t

def hooks (a : Attempt) : Hooks State where
  call := invoke a
  callable _ fn := decide (Id.getter ≤ fn ∧ fn ≤ Id.ctor)

theorem origins (a : Attempt) :
    (initial a).node Id.src = some (source a.source) ∧
    (initial a).node Id.iter = some (iteratorObject a.source) ∧
    (initial a).node Id.result = some (resultObject a.source) ∧
    (initial a).node Id.first = none := ⟨rfl,rfl,rfl,rfl⟩

theorem closed {h t : Memory} {a : Attempt} {status} {n : Number}
    (did : invoke a Id.close (.object Id.iter) [] h = (status,t))
    (valid : t.extra.bad = false) (before : h.extra.count = some n) :
    ∃ m, Compound.ArithmeticNumber.sum n (.ofNat 1) = some m ∧
      t.extra.count = some m ∧ status = .normal .undef := by
  let s := {h with extra:={h.extra with log:=(Id.close,.object Id.iter,[])::h.extra.log}}
  change returned s = _ at did
  have count : s.extra.count = some n := before
  rw [returned,count] at did
  cases sum : Compound.ArithmeticNumber.sum n (.ofNat 1) with
  | none =>
    change (match Compound.ArithmeticNumber.sum n (.ofNat 1) with
      | none => unsupported s
      | some v => (.normal .undef,{s with extra:={s.extra with count:=some v}})) = _ at did
    rw [sum] at did
    cases did;cases valid
  | some m =>
    change (match Compound.ArithmeticNumber.sum n (.ofNat 1) with
      | none => unsupported s
      | some v => (.normal .undef,{s with extra:={s.extra with count:=some v}})) = _ at did
    rw [sum] at did
    cases did;exact ⟨_,rfl,rfl,rfl⟩
end JsProof.Test262.IteratorCopy
