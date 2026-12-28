import Test262TypedStaticValuesRead

/-!
Array iterators use the shared indexed next operation and ordinary
data lookup, including holes. Indexed writes retain their primitive
sources in chronological order. Later replay checks the full column
against each typed format. Neither the mapper nor the input source
can access a partially populated result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)


def mapId := TypedStaticGate.Id.fresh

structure State where
  bad : Bool := false
  cursor : Cursor := ⟨none,.value,0⟩
  began : Bool := false
  made : Bool := false
  count : Nat := 0
  mapped : List (V × List V) := []
  raw : Column := []
  error : Option ObjectId := none

abbrev Memory := Heap State

def object (n : Nat) := ordinary.put lengthKey (.fresh (number n))

def Source.value : Source → Object
  | .items _ => TypedStaticGate.ordinary
  | .array xs => Arrays.build (some TypedStaticGate.Id.arrayProto) xs.length xs
  | .ordinary fields len =>
    fields.foldl (fun obj p => obj.put (.string p.1) (.fresh p.2)) (object len)
  | .getter len => (object len).put (Assign.indexKey 0) (.accessor (some TypedStaticGate.Id.getter) none false false)

def initial (src : Source) : Memory :=
  let r := TypedStaticGate.initial .empty
  ⟨(r.nodes.set TypedStaticGate.Id.src src.value) ++ [ordinary],{}⟩

def Mapper.value : Mapper → V
  | .absent => .undef
  | _ => .object mapId

def Batch.ctor (b : Batch) := if b.custom then TypedStaticGate.Id.ctor else TypedStaticGate.Id.typed

def Batch.context (b : Batch) : Context :=
  let args := match b.input with
    | .items xs => Input.ofItems xs
    | _ => Input.from (.object TypedStaticGate.Id.src) b.mapper.value .undef TypedStaticGate.symbol
  ⟨.object b.ctor,args⟩

def exception (h : Memory) : Outcome State V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),{t with extra := {t.extra with error := some id}})

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra := {h.extra with bad := true}})

def proto : Iteration.Indexed.Layout := ⟨TypedStaticGate.Id.root,TypedStaticGate.Id.arrayProto⟩

def advance (h : Memory) : Outcome State V :=
  let w := Iteration.Indexed.World.mk h h.extra.cursor
  match Iteration.Indexed.next (Iteration.Indexed.plain proto) w with
  | none => unsupported h
  | some (id,t) =>
    (.normal (.object id),{t.heap with extra := {t.heap.extra with cursor := t.cursor}})

def times : Datum → V → Option V
  | .big z,.primitive (.big x) => some (.primitive (.big (x*z)))
  | .number n,.primitive (.number x) => do return .primitive (.number (← ObjectBox.numeric true x n))
  | _,_ => none

def mapOp (m : Mapper) (h : Memory) (self : V) (args : List V) : Outcome State V :=
  let t := {h with extra := {h.extra with mapped := h.extra.mapped ++ [(self,args)]}}
  match m,args with
  | .throwing,[_,_] => exception t
  | .times d,[x,_] => match times d x with
    | some y => (.normal y,t)
    | none => unsupported t
  | _,_ => unsupported t

def call (b : Batch) : Calls State := fun fn self args h =>
  if fn = mapId then mapOp b.mapper h self args
  else if args ≠ [] then unsupported h
  else if fn = TypedStaticGate.Id.getter ∧ self = .object TypedStaticGate.Id.src then exception h
  else if fn = TypedStaticGate.Id.openIt ∧ self = .object TypedStaticGate.Id.src ∧ h.extra.began = false then
    (.normal (.object TypedStaticGate.Id.iter),{h with extra := {h.extra with
      cursor := ⟨some TypedStaticGate.Id.src,.value,0⟩, began := true}})
  else if fn = TypedStaticGate.Id.next ∧ self = .object TypedStaticGate.Id.iter ∧ h.extra.began = true then advance h
  else unsupported h

def hooks (b : Batch) : Hooks State :=
  ⟨call b,fun _ i => decide (i = mapId ∨ i = TypedStaticGate.Id.getter ∨ i = TypedStaticGate.Id.openIt ∨ i = TypedStaticGate.Id.next)⟩

def construct (b : Batch) (h : Memory) (id : ObjectId) (xs : List V) :
    Option (Outcome State V) := do
  guard (id = b.ctor ∧ xs = [number b.input.size])
  guard (h.extra.made = false ∧ h.nodes.length ≤ targetId)
  let count := if b.custom then h.extra.count+1 else h.extra.count
  return (.normal target,{h with extra := {h.extra with made := true,count := count}})

def write (big : Bool) (n : Nat) (h : Memory) (id : ObjectId) (k : Nat) (x : V) :
    Option (Outcome State Unit) := do
  guard (h.extra.made ∧ id = targetId ∧ k = h.extra.raw.length ∧ k < n)
  match x with
  | .symbol _ => return (.typeError,h)
  | .primitive v =>
    match ← TypedArrayWrite.scalar big v with
    | .normal _ => return (.normal (),{h with extra := {h.extra with raw := h.extra.raw ++ [v]}})
    | .typeError => return (.typeError,h)
    | .throwValue e => return (.throwValue e,h)
  | _ => none

def q (b : Batch) := Request.direct b.input.size
def layout (b : Batch) (e : Element) := (q b).layout e .passthrough
def receipt (b : Batch) (e : Element) := (layout b e).record (.live ((q b).capacity e))

def ops (b : Batch) (e : Element) : Ops State where
  hooks := hooks b
  constructor := fun _ id => decide (id = TypedStaticGate.Id.typed ∨ id = TypedStaticGate.Id.ctor)
  construct := construct b
  slots := fun h id => if h.extra.made = true ∧ id = targetId then some (layout b e).view else none
  load := fun _ _ => .live ((q b).capacity e)
  length := fun h id => (Iteration.Indexed.size h id).map fun n => (.normal n,h)
  put := write b.g.big b.input.size
end JsProof.Test262.TypedStaticValues
