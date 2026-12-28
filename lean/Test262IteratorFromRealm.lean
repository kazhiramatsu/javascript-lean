import Test262IteratorFromRead
import ObjectIteratorAppend
import ObjectCallbackFrames

/-!
Distinct intrinsic objects for the wrapper, primitive string lookup
and String Iterator. String contents live in an internal slot, never
an own JavaScript property. Yielded chunks use the same UTF-16
iterator as String.prototype[Symbol.iterator].
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

def base := IteratorShape.initial.nodes.length
def wrapProto := base
def nextFn := base+1
def returnFn := base+2
def stringProto := base+3
def stringFn := base+4
def textIterator := base+5
def textNext := base+6

def cfg : Iteration.From.Config :=
  ⟨Symbols.Constant.iterator.id,stringProto,iterProto,wrapProto⟩

def wrapper : Object :=
  {prototype := some iterProto,properties := [(nextKey,hidden nextFn),(returnKey,hidden returnFn)]}

def strings : Object :=
  {prototype := some root,properties := [(IteratorStream.iteratorKey,hidden stringFn)]}

def textProto : Object :=
  {prototype := some iterProto,properties := [(nextKey,hidden textNext)]}

def func := IteratorShape.ordinaryFunction

def initial : Memory :=
  {IteratorShape.initial with nodes := IteratorShape.initial.nodes ++
    [wrapper,func,func,strings,func,textProto,func]}

theorem prototype_slots :
    IteratorShape.readPrototype initial iterCtor = some cfg.iterProto ∧
    initial.node cfg.wrapperProto = some wrapper ∧
    initial.node cfg.stringProto = some strings := ⟨rfl,rfl,rfl⟩

def literal (h : Memory) : Input → Option (V × Memory)
  | .literal v => some (.primitive v,h)
  | .freshSymbol => some (.symbol (h.nodes.length+20),h)
  | .string s => some (IteratorStream.create h stringProto [.text s])
  | .array xs => do
    let a ← Arrays.literal (some IteratorTrace.arrayProto) (xs.map (fun v => some (.primitive v)))
    let (i,t) := h.allocate a
    return (.object i,t)

def stringData (h : Memory) : V → Option Text
  | .primitive (.text s) => some s
  | .object i => do
    let o ← h.node i
    guard (decide (o.prototype = some stringProto))
    let [.text s] ← (data h).sequences.lookup i | none
    return s
  | _ => none

def beginText (h : Memory) (self : V) : Option Response := do
  let s ← stringData h self
  let chunks := Strings.Iteration.split s
  let (v,t) := IteratorStream.create h textIterator (chunks.map Datum.text)
  return (.normal v,t)

theorem text_values {h self out} (ok : beginText h self = some out) :
    ∃ s chunks i, stringData h self = some s ∧
      Strings.Iteration.Drains (.ready s) chunks ∧ chunks.flatten = s ∧
      out.1 = .normal (.object i) ∧ h.node i = none ∧ out.2.node i = some {prototype := some textIterator} ∧
      (data out.2).sequences.lookup i = some (chunks.map Datum.text) := by
  obtain ⟨s,read,eq⟩ := unpack ok
  cases eq
  let chunks := Strings.Iteration.split s
  have hit := IteratorStream.created (h := h) (p := textIterator)
    (xs := chunks.map Datum.text) rfl
  obtain ⟨i,same,fresh,node,values⟩ := hit
  exact ⟨s,chunks,i,read,Strings.Iteration.drains s,Strings.Iteration.roundtrip s,
    congrArg Objects.Completion.normal same,fresh,node,values⟩

def advanceText (h : Memory) (self : V) : Option Response := do
  let .object i := self | none
  let o ← h.node i
  guard (decide (o.prototype = some textIterator))
  let xs ← (data h).sequences.lookup i
  return IteratorStream.series h i .next xs

def fn : Request → ObjectId
  | .next => nextFn
  | .leave => returnFn

def property : Request → Key
  | .next => nextKey
  | .leave => returnKey

def object : Object := {prototype := some root}

def result (v : ObjectResult) : Object :=
  {prototype := some root,properties :=
    [(doneKey,.fresh (flag v.done)),(valueKey,.fresh (.primitive v.value))]}

inductive User where
  | generate (code : Source)
  | failed
  | forward (n : ObjectId)
  | answer (value : V)
  | simple (out : ObjectResult)
  | report (name : String) (out : ObjectResult)
  | getter (effects : ObjectId) (label : Text) (returned : Datum)

structure Env where
  users : List (ObjectId × User) := []
  source : Option Source := none

def one (i : ObjectId) (a : User) : Env := {users := [(i,a)]}
end JsProof.Test262.IteratorFrom
