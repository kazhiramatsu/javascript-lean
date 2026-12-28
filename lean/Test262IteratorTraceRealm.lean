import Test262IteratorTraceRead

/-!
One ordinary heap contains all prototype links, callback functions,
return methods, iterator-result objects and error instances. Every
helper has its own suspended cursor. The phase in the active cell
belongs only to the current activation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

inductive Code where
  | action (a : Action)
  | generator
  | advance
  | callback (fn : Callback)
  | helper (q : Request)
  | values
  | item (owner array : ObjectId)

structure Frame where
  outer : Record
  cursor : Cursor
  phase : Phase

structure Registers where
  locals : List (String × Bool × V) := []
  classes : List (String × ObjectId) := []
  methods : List (ObjectId × Code) := []
  frames : List (ObjectId × Frame) := []
  generator : Option (List Datum) := none
  sequences : List (ObjectId × List Datum) := []
  arrayDone : List ObjectId := []
  invalid : Bool := false

abbrev Cell := Iteration.Helper.Cell Registers
abbrev Memory := Iteration.Helper.Memory Registers
abbrev Response := Iteration.Helper.Answer Registers

def data (h : Memory) := h.extra.data

def save (h : Memory) (d : Registers) : Memory :=
  {h with extra := {h.extra with data := d}}

def stuck (h : Memory) : Response := (.typeError,save h {(data h) with invalid := true})

def root := IteratorPlan.initial.nodes.length
def nextFn := root+1
def returnFn := root+2
def helperProto := root+3
def valuesFn := root+4
def arrayProto := root+5

def helperObject : Object := {prototype := some iterProto,properties :=
  [(nextKey,hidden nextFn),(returnKey,hidden returnFn)]}

def arrayObject : Object := {prototype := some root,properties :=
  [(.symbol Symbols.Constant.iterator.id,hidden valuesFn)]}

def initial : Memory :=
  ⟨IteratorPlan.initial.nodes ++ [{},{},{},helperObject,{},arrayObject],
    ⟨.suspendedStart,{methods := [(valuesFn,.values),(nextFn,.helper .next),
      (returnFn,.helper .leave)]}⟩⟩

def insert (h : Memory) (c : Code) : ObjectId × Memory :=
  let (id,t) := h.allocate {}
  (id,save t {(data t) with methods := (id,c)::(data t).methods})

def setLocal (h : Memory) (x : String) (canWrite : Bool) (v : V) :=
  save h {(data h) with locals := (x,canWrite,v)::(data h).locals}

def localValue (h : Memory) (x : String) : Option V := do
  let (_,v) ← (data h).locals.lookup x
  return v

def bump (h : Memory) : Option String → Option Memory
  | none => some h
  | some x => do
    let (true,.primitive (.number n)) ← (data h).locals.lookup x | none
    let m ← Compound.ArithmeticNumber.sum n (.ofNat 1)
    return setLocal h x true (.primitive (.number m))

theorem incremented {h x t} (ok : bump h (some x) = some t) :
    ∃ n m, (data h).locals.lookup x = some (true,.primitive (.number n)) ∧
      Compound.ArithmeticNumber.sum n (.ofNat 1) = some m ∧
      t = setLocal h x true (.primitive (.number m)) := by
  obtain ⟨⟨b,v⟩,got,rest⟩ := unpack ok
  cases b with
  | false => cases rest
  | true =>
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        obtain ⟨m,add,eq⟩ := unpack rest
        cases eq
        exact ⟨n,m,got,add,rfl⟩
      | _ => cases rest
    | _ => cases rest

def descriptor (h : Memory) (m : Member) : Descriptor × Memory :=
  let (id,t) := insert h (match m with
    | .method a | .getter a => .action a
    | .generator => .generator)
  match m with
  | .method _ => (hidden id,t)
  | _ => (.accessor (some id) none false true,t)

def define (h : Memory) (cls : Class) : Option Memory := do
  guard (((data h).classes.lookup cls.name).isNone)
  let (next,h) := descriptor h cls.next
  let (rest,h) := match cls.close with
    | none => ([],h)
    | some m =>
      let (r,h) := descriptor h m
      ([(returnKey,r)],h)
  let clsId := h.nodes.length
  let (_,h) := h.allocate (IteratorPlan.ctorObject (clsId+1) (some IteratorPlan.iterCtor))
  let (_,h) := h.allocate {prototype := some iterProto,properties :=
    [(key "constructor",hidden clsId),(nextKey,next)] ++ rest}
  return save h {(data h) with classes := (cls.name,clsId)::(data h).classes}

def instanceOf (h : Memory) (ctor : ObjectId) : Option (ObjectId × Memory) := do
  let .object p ← staticRead h ctor (key "prototype") | none
  return h.allocate {prototype := some p}

theorem instanceOf_fresh {h ctor i t} (ok : instanceOf h ctor = some (i,t)) :
    ∃ p, staticRead h ctor (key "prototype") = some (.object p) ∧
      h.node i = none ∧ t.node i = some {prototype := some p} := by
  obtain ⟨v,get,rest⟩ := unpack ok
  cases v with
  | object p =>
    cases rest
    exact ⟨p,get,h.allocate_fresh {prototype := some p},h.node_allocate {prototype := some p}⟩
  | _ => cases rest

def raise (h : Memory) (x : String) : Response :=
  match IteratorPlan.initial.extra.errors.lookup x with
  | some ctor =>
    match instanceOf h ctor with
    | some (id,t) => (.throwValue (.object id),t)
    | none => stuck h
  | none => stuck h

def allocate (h : Memory) (o : Object) : Response :=
  let (id,t) := h.allocate o
  (.normal (.object id),t)

def result (h : Memory) (v : V) (done : Bool) : Response := Iteration.Helper.output root v done h

def setFrame (h : Memory) (i : ObjectId) (f : Frame) : Memory :=
  save h {(data h) with frames := (i,f)::(data h).frames}

theorem setFrame_phase (h : Memory) (i : ObjectId) (f : Frame) :
    (setFrame h i f).extra.phase = h.extra.phase := rfl

def createHelper (h : Memory) (r : Record) (op : Iteration.Helper.Op) : Response :=
  let (id,t) := h.allocate {prototype := some helperProto}
  (.normal (.object id),setFrame t id ⟨r,⟨op,0⟩,.suspendedStart⟩)
end JsProof.Test262.IteratorTrace
