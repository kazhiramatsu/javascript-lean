import Test262TypedSubDetachSetup

/-!
The species holder is populated before assignment to the view. Keep the
saved internal offset distinct from the public getter after detachment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Prepared)
open TypedArrays.Species (Arguments number Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh fresh_length)

def protoId := 16
def receiverId := 17
def base :=
  TypedSpecies.initial.setNode customId
    {properties:=[(key "prototype",.data (.object protoId) true false false)]}
def literal : Object := ({} : Object).put symbol (.data (.object customId) true true true)
def filled := base.setNode 3 literal
def stored := filled.setNode 0 (({prototype:=some 1} : Object).put SpeciesConstructor.ctorKey (.fresh (.object 3)))
def newField : Properties.Fields :=
  {value:=some (.object customId),writable:=some true,enumerable:=some true,configurable:=some true}

structure Installed : Prop where
  ordinary : TypedArrayIndex.Classified SpeciesConstructor.ctorKey .ordinary
  empty : base.node 3 = some {}
  defined : Properties.Applied {} symbol newField literal
  assigned : TypedSpecies.Changed filled (.write .own (.object 3)) stored

inductive Event where
  | valueOf (self : V)
  | detach (buffer : Nat)
  | produce (fn : Nat) (self : Nat) (args : List V)

structure State where
  off : Bool := false
  log : List Event := []

abbrev Memory := Heap State

def argument := 8
def valueId := 7

def initial : Memory :=
  let obj := ({} : Object).put Conversion.valueOfKey (.data (.object valueId) true true true)
  ⟨(stored.setNode argument obj).nodes,{}⟩

def detach (h : Memory) : Memory :=
  ⟨h.nodes, ⟨true,h.extra.log ++ [Event.valueOf (.object argument), Event.detach sourceBuffer]⟩⟩

def current (e : Element) (h : Memory) : Witness :=
  ⟨0,(sample e).view,if h.extra.off then .detached else (sample e).capacity⟩

structure DetachedSource (e : Element) (f : Factory) : Prop where
  host : Detached ((source e).layout e f) ((source e).capacity e)
  before : current e initial = sample e
  after : (current e (detach initial)).capacity = .detached
  hidden : (current e (detach initial)).byteOffset = 0
  sameSlots : (current e (detach initial)).view = (sample e).view
  saved : (current e (detach initial)).view.offset = e.bytes

theorem detached (e : Element) (f : Factory) : DetachedSource e f :=
  ⟨TypedArraySetup.detach _ _,rfl,rfl,rfl,rfl,rfl⟩
theorem installed : Installed :=
  ⟨TypedSpecies.ordinary.1,rfl,Properties.define_iff.mp rfl,TypedSpecies.changed rfl⟩

end JsProof.Test262.TypedSubDetach
