import Test262IteratorZipRowsSyntax

/-!
Each array cursor and each returned pair belongs to a distinct
closure. A return result has its own two accessors, which this
profile must prove never to read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod arrayConstructor)

structure Input where
  label : String
  name : Text
  elements : List V
  deriving Repr, Lean.ToExpr

structure Program where
  keyed : Bool
  modes : List Text
  sources : List Input
  enter : Text
  loop : Text
  expected : List Text
  short : List Text
  full : List Text
  deriving Repr, Lean.ToExpr

inductive Function where
  | advance (cursor : ObjectId)
  | leave
  | read (pair : Option ObjectId) (done : Bool)

structure Binding where
  self : ObjectId
  name : Text
  role : Function

structure State where
  cursors : List (ObjectId × Indexed.Cursor) := []
  closures : List (ObjectId × Binding) := []
  log : List Text := []
  invalid : Bool := false

abbrev Memory := Helper.Memory State
abbrev Answer := Helper.Answer State
abbrev Frame := Heap (Zip.Consumer.Frame State)
abbrev Context := Zip.Consumer.Context State

def data (h : Memory) := h.extra.data
def save (h : Memory) (d : State) : Memory := {h with extra := {h.extra with data := d}}
def log (h : Memory) (s : Text) := save h {data h with log := s :: (data h).log}
def stuck (h : Memory) : Answer := (.typeError,save h {data h with invalid := true})

def initial : Memory := ⟨IteratorZipRows.initial.nodes,⟨.suspendedStart,{}⟩⟩
def indexed : Indexed.Ops (Helper.Cell State) := Indexed.plain ⟨0,arrayProto⟩

def dense (h : Memory) (xs : List V) : Option (ObjectId × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (xs.map some)
  return h.allocate obj

def cursor (h : Memory) (xs : ObjectId) : ObjectId × Memory :=
  let (id,t) := h.allocate {prototype := some arrayIterProto}
  let st := Indexed.start t xs .value
  (id,save t {data t with cursors := (id,st.cursor)::(data t).cursors})

def functions (h : Memory) (name : Text) (a b : Function)
    (mk : ObjectId → ObjectId → Object) : ObjectId × Memory :=
  let (u,h) := h.allocate routine
  let (v,h) := h.allocate routine
  let (id,t) := h.allocate (mk u v)
  let closures := (u,⟨id,name,a⟩)::(v,⟨id,name,b⟩)::(data t).closures
  (id,save t {data t with closures := closures})

def factory (h : Memory) (input : Input) : Option (ObjectId × Memory) := do
  let (items,h) ← dense h input.elements
  guard (Indexed.read h items (key "values") = some (.object valuesId))
  let (i,t) := cursor h items
  return functions t input.name (.advance i) .leave fun n r =>
    {root with properties := [(nextKey,.fresh (.object n)),(returnKey,.fresh (.object r))]}

def wrapper (h : Memory) (name : Text) (pair : Option ObjectId) : ObjectId × Memory :=
  functions h name (.read pair true) (.read pair false) fun d v =>
    {root with properties := [
      (IteratorResult.doneKey,.accessor (some d) none true true),
      (IteratorResult.valueKey,.accessor (some v) none true true)]}
end JsProof.Test262.IteratorZipResult
