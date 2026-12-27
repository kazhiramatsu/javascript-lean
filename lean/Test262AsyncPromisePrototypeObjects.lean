import ObjectAccess
import ObjectArrayCreate
import ObjectArrayDefine
import ObjectDescriptor

/-!
A finite ordinary heap projects the relevant intrinsic properties. Array prototype has the special array length descriptor. Index definition goes through ArraySetLength-compatible rules. Accessor calls keep the original receiver. One reserved Test262Error identity is used by the throwing setter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open Objects (Key Object Descriptor ObjectId)
open Objects.Assign (indexKey)

-- These identities are in the same heap. The model reserves input,
-- result and record addresses before committing the corresponding arrays.
def sentinel : ObjectId := 0
def proto : ObjectId := 1
def source : ObjectId := 2
def result : ObjectId := 3
def method : ObjectId := 4
def getter : ObjectId := 5
def setter : ObjectId := 6
def record : ObjectId := 7
def thenKey := Key.string [116,104,101,110]
def zero := indexKey 0

structure Invocation where
  id : ObjectId
  receiver : Objects.Value
  args : List Objects.Value
  deriving Repr, DecidableEq

abbrev Heap := Objects.Heap (List Invocation)

def calls : Objects.Calls (List Invocation) := fun id receiver args h =>
  let t := {h with extra := h.extra ++ [⟨id,receiver,args⟩]}
  if id == getter then (.throwValue (.object sentinel),t)
  else if id == setter then (.throwValue (.object 8),t)
  else (.typeError,t)

def blank := Objects.Arrays.build none 0 []
def initial : Heap := ⟨[{},blank,{},{},{},{},{},{},{}],[]⟩

def define (h : Heap) (k : Key) (d : Objects.Properties.Fields) : Option Heap := do
  guard (k != Objects.Assign.lengthKey)
  let base ← h.node proto
  let (n,w) ← Objects.Arrays.lengthOf base
  let descriptor ← Objects.Properties.validate base.extensible (base.own k) d
  let t ← Objects.Arrays.defineSlot base n w k descriptor
  return h.setNode proto t

def writeMethod (h : Heap) : Option Heap := do
  let (.normal true,t) ← Objects.set calls h proto thenKey (.object method) (.object proto) 1
    | none
  return t

def installGetter (h : Heap) := define h thenKey
  { getter := some (some getter), configurable := some true }
def installSetter (h : Heap) := define h zero { setter := some (some setter) }

def removeThen (h : Heap) : Option Heap := do
  let base ← h.node proto
  let d ← base.own thenKey
  guard d.configurable
  return h.setNode proto (base.erase thenKey)

def allocate (h : Heap) (id : ObjectId) (values : List Objects.Value) : Option Heap := do
  let _ ← h.node id
  let array ← Objects.Arrays.literal (some proto) (values.map some)
  return h.setNode id array

def get (h : Heap) (id : ObjectId) (key : Key) :=
  Objects.get calls h id key (.object id) 2

end JsProof.Test262.AsyncPromisePrototype
