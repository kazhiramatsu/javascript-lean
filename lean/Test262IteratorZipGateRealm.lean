import Test262IteratorZipRun
import ObjectIteratorFrom
import ObjectIteratorGate

/-!
Shared object graph for the static methods and the referenced intrinsic.
The harness lookup for %IteratorHelperPrototype% is the prototype of
Iterator.from([]).drop(0). The closed projection executes the array
iterator acquisition and validates drop(0) without consuming an element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto)
open IteratorDraft (base ctor arrayProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def array : Object := Arrays.build (some arrayProto) 0 []
def makeThrow := 16
def stringProto := 17
def stringIterator := 18
def stringCursor := 19
def stringNext := 20
def fromId := 21
def dropId := 22

def realm : Memory :=
  let p := ((initial.node base).getD {}).put (key "drop") (.data (.object dropId) true false true)
  let c := ((initial.node ctor).getD {}).put (key "from") (.data (.object fromId) true false true)
  let t := (initial.setNode base p).setNode ctor c
  let text : Object := {root with properties :=
    [(.symbol symbol,.data (.object stringIterator) true false true)]}
  let it : Object := {prototype := some base,properties := [hidden "next" (.object stringNext) true]}
  {t with nodes := t.nodes ++ [routine,text,routine,it,routine,routine,routine]}

/-- A String iterator used as padding for zero columns is acquired and
closed without a single advance. Requesting stringNext is unsupported. -/
def call : Calls (Helper.Cell State) := fun id self args h =>
  if id = makeThrow then IteratorZip.answer h (.raises .test)
  else if id = stringIterator then
    match self,args with
    | .object i,[] =>
      if (h.node i).map Object.prototype = some (some stringProto) then
        let (j,t) := h.allocate {prototype := some stringCursor}
        (.normal (.object j),t)
      else IteratorZip.stuck h
    | _,_ => IteratorZip.stuck h
  else IteratorZip.call id self args h

def hooks : Hooks (Helper.Cell State) where
  call := call
  callable h id := id == makeThrow || id == stringIterator || id == stringNext ||
    IteratorZip.hooks.callable h id

def dropOps : Guard.Context (Helper.Cell State) :=
  ⟨hooks,1,fun _ => none,fun h => (.undef,IteratorZip.save h {data h with invalid := true})⟩

def fromConfig : From.Config := ⟨symbol,stringProto,base,0⟩

def harness : Option ObjectId := do
  guard (Indexed.read realm ctor (key "from") = some (.object fromId))
  let (a,h) := realm.allocate array
  let (.normal it,t) ← From.run hooks fromConfig h (.object a) | none
  guard (Indexed.read t it.id (key "drop") = some (.object dropId))
  let (.normal (some (.finite 0),_),u) ←
    Guard.enter dropOps .draft .limit t (num 0) (.object it.id) | none
  guard (!(data u).invalid)
  let (i,v) := u.allocate {prototype := some helperProto}
  (← v.node i).prototype

set_option exponentiation.threshold 4096 in
theorem prototype_obtained : harness = some helperProto := rfl

def world (h : Memory) : GeneratorMeta.World :=
  {IteratorDraft.graph with heap := ⟨h.nodes,()⟩}

def static (h : Memory) (keyed : Bool) : Bool :=
  let m := IteratorZip.method keyed
  decide ((world h).data ctor (key m.key) = some (.object m.id))

theorem installed (keyed : Bool) :
    static realm keyed = true ∧ IteratorDraft.Installed (IteratorZip.method keyed) := by
  refine ⟨?_,IteratorDraft.installed _⟩
  cases keyed <;> rfl

end JsProof.Test262.IteratorZipGate
