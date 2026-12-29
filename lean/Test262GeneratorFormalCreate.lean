import Test262FunctionMetadataFacts
import Test262GeneratorMetaFacts
import Test262GeneratorPause
import Test262GeneratorMethodState
import ObjectArrayDescriptor

/-!
An initializer directly assigning an anonymous generator to f gives
it the name f. A generator inside the array literal is evaluated in
a distinct assignment context. Loading element zero into f retains
the original identity and the empty function name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorFormal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii generatorBase prototypeObject fn link data_get intrinsicHeap)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)

inductive Site where
  | declaration | initializer | element
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.name : Site → String
  | .declaration => "foo"
  | .initializer => "f"
  | .element => ""

def Site.parameter : Site → String
  | .declaration => "await"
  | _ => "a"

def Site.project (site : Site) : FunctionMetadata.FunctionValue :=
  ⟨.generator,if site = .declaration then some "foo" else none,[⟨site.parameter,none⟩],site != .element⟩

theorem inference (site : Site) :
    site.project.title (FunctionMetadata.ascii "f") .data = ascii site.name ∧
      site.project.arity = 1 := by
  cases site <;> exact ⟨rfl,rfl⟩

def data (h : Store) (i : ObjectId) (k : Key) : Option V :=
  GeneratorMeta.World.data {helpers:=.plain,heap:=h} i k

theorem read {h i k v} (ok : data h i k = some v) (call : Calls Unit) :
    Get call h i k (.object i) 12 (.normal v,h) :=
  data_get (h:={helpers:=.plain,heap:=h}) ok call

structure Binding where
  heap : Store
  id : ObjectId

def allocate (h : Store) (site : Site) : Binding :=
  let (p,t) := h.allocate prototypeObject
  let (i,u) := t.allocate (fn generatorBase site.name 1 [link p true])
  ⟨u,i⟩

theorem named (h : Store) (site : Site) :
    let b := allocate h site
    let p := (h.allocate prototypeObject).1
    let closure := fn generatorBase site.name 1 [link p true]
    b.heap.node b.id = some closure ∧ closure.own (key "name") =
      some (.data (str site.name) false false true) ∧ closure.own (key "length") =
      some (.data (num 1) false false true) :=
  ⟨(h.allocate prototypeObject).2.node_allocate _,rfl,rfl⟩

def arrayPrototype := intrinsicHeap.nodes.length
def realm := (intrinsicHeap.allocate {prototype:=some 0}).2
def empty := Arrays.build (some arrayPrototype) 0 []
def index := Assign.indexKey 0
def entry (i : ObjectId) := Properties.Fields.full (.fresh (.object i))

def fromArray : Option Binding := do
  let (a,h) := realm.allocate empty
  let b := allocate h .element
  let new ← Arrays.element empty 0 true index (entry b.id)
  let t := b.heap.setNode a new
  let .object id ← data t a index | none
  return ⟨t,id⟩

def define : Site → Option Binding
  | .element => fromArray
  | site => some (allocate realm site)

theorem element (call : Calls Unit) :
    let (a,h) := realm.allocate empty
    let b := allocate h .element
    ∃ obj, Arrays.Element empty 0 true index (entry b.id) obj ∧
      fromArray = some ⟨b.heap.setNode a obj,b.id⟩ ∧
      Get call (b.heap.setNode a obj) a index (.object a) 12
        (.normal (.object b.id),b.heap.setNode a obj) ∧
      obj.own (key "length") = some (Arrays.lengthDesc 1 true) :=
  ⟨_,Arrays.element_iff.mp rfl,rfl,read rfl call,rfl⟩

theorem title {site : Site} {b} (ok : define site = some b) :
    data b.heap b.id (key "name") = some (str site.name) := by
  cases site <;> cases ok <;> rfl

def iterator (b : Binding) : Option (ObjectId × Store) := do
  let .object p ← data b.heap b.id (key "prototype") | none
  return b.heap.allocate {prototype:=some p}

theorem constructed {b i h} (ok : iterator b = some (i,h)) :
    ∃ p, (∀ call, Get call b.heap b.id (key "prototype") (.object b.id) 12
      (.normal (.object p),b.heap)) ∧ b.heap.node i = none ∧
        h.node i = some {prototype:=some p} := by
  obtain ⟨value,access,more⟩ := unpack ok
  cases value with
  | object p =>
    cases more
    exact ⟨_,read access,b.heap.allocate_fresh {prototype:=some p},b.heap.node_allocate _⟩
  | _ => cases more
end JsProof.Test262.GeneratorFormal
