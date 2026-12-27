import Test262KeyedGroupNegative
import Test262KeyedIteratorRealm

/-!
Each closed exercise has one selected iterator protocol. Private method
identities project only that protocol. A snapshot contains the actual
items value, callback identity, captures and effect counters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)

def first := KeyedIterator.realm.nodes.length
def valuesFn := first
def nextFn := first + 1
def returnFn := first + 2
def keyFn := first + 3
def cbFn := first + 4
def groupFn := first + 5
def iteratorProto := first + 6

def owner : Mode → ObjectId
  | .collection => KeyedTable.ctor .map
  | .property => ObjectBox.Brand.ordinary.ctor

def withMethod (o : Object) (k : Key) (fn : ObjectId) :=
  o.put k (ClassDefinition.method fn)

def groupOwner : Mode → Object
  | .collection => KeyedTable.builtin .map
  | .property => ObjectBox.builtin .ordinary

def patch (h : World) (b : ObjectBox.Brand) :=
  h.setNode b.prototype (withMethod (ObjectBox.prototype b) KeyedConstructor.iteratorKey valuesFn)

def realm (x : Exercise) : World :=
  let o := withMethod KeyedTable.object Keyed.Constructor.nextKey nextFn
  let nodes := KeyedIterator.realm.nodes ++ List.replicate 5 (ObjectBox.functionObject 0) ++
    [ObjectBox.functionObject 2,o]
  let h : World := ⟨nodes,{}⟩
  let h := h.setNode (owner x.mode) (withMethod (groupOwner x.mode) (key "groupBy") groupFn)
  match x.source with
  | .array _ => patch h .array
  | .string _ => patch h .string
  | _ => h

def objectKey := KeyedTable.object.put Conversion.toStringKey (.fresh (.object keyFn))

def eval (ref : Option ObjectId) : Expr → Option V
  | .literal d => some (.primitive d)
  | .bound => do return .object (← ref)

def evalList (ref : Option ObjectId) : List Expr → Option (List V)
  | [] => some []
  | x::xs => do return (← eval ref x)::(← evalList ref xs)

def makeArgument (h : World) (ref : Option ObjectId) : Source → Option (V × World)
  | .array xs => do ObjectBox.literalArray h (← evalList ref xs)
  | .string s => some (.primitive (.text s),h)
  | .missing d => do
    let (i,t) := h.allocate KeyedTable.object
    let z ← KeyedConstructor.patch t i KeyedConstructor.iteratorKey (.primitive d)
    return (.object i,z)
  | .nextThrows =>
    let o := KeyedTable.object.put KeyedConstructor.iteratorKey (.fresh (.object valuesFn))
    let (i,t) := h.allocate (o.put Keyed.Constructor.nextKey (.fresh (.object nextFn)))
    some (.object i,t)
  | .endless _ => do
    let (i,t) := h.allocate KeyedTable.object
    let z ← KeyedConstructor.patch t i KeyedConstructor.iteratorKey (.object valuesFn)
    return (.object i,z)

def makeCallback (h : World) : Body → V × World
  | .primitive d => (.primitive d,h)
  | .blank =>
    let (i,t) := h.allocate KeyedTable.object
    (.object i,t)
  | _ => (.object cbFn,h)

def initRef (h : World) : Option Coercer → Option ObjectId × World
  | none => (none,h)
  | some _ =>
    let (i,t) := h.allocate objectKey
    (some i,t)

structure Registers where
  base : ObjectBox.State
  input : V
  ref : Option ObjectId
  iterator : Option ObjectId := none
  next : Option V := none
  rest : Strings.Iteration.Cursor := .completed
  pulls : Nat := 0
  index : Nat := 0
  visits : Nat := 0
  conversions : Nat := 0
  calls : Nat := 0
  closes : Nat := 0
  failedKey : Option ObjectId := none
  error : Option ObjectId := none
  poison : Bool := false

abbrev Memory := Heap Registers
abbrev Response := Outcome Registers V
abbrev Finished (x : Exercise) := End Registers x.mode

def project (h : Memory) : World := ⟨h.nodes,h.extra.base⟩

def setup (x : Exercise) : Option (Request × Memory) := do
  let (ref,h) := initRef (realm x) x.object
  KeyedTable.verifyRead h (owner x.mode) (key "groupBy") (.object groupFn)
  let (items,t) ← makeArgument h ref x.source
  let (callback,u) := makeCallback t x.callback
  return (⟨items,callback⟩,⟨u.nodes,{base := u.extra,input := items,ref := ref}⟩)

def bad (h : Memory) : Response :=
  (.throwValue .undef,{h with extra := {h.extra with poison := true}})

def raise (h : Memory) : Response :=
  let (i,t) := h.allocate KeyedTable.object
  (.throwValue (.object i),{t with extra := {t.extra with error := some i}})

theorem exact_source {x : Exercise} {req : Request} {h : Memory}
    (ok : setup x = some (req,h)) :
    ∃ ref w t, initRef (realm x) x.object = (ref,w) ∧
      ClassBoxed.Data w (owner x.mode) (key "groupBy") (.object groupFn) ∧
      makeArgument w ref x.source = some (req.items,t) ∧
      req.items = h.extra.input ∧ ref = h.extra.ref ∧ req.callback = (makeCallback t x.callback).1 := by
  obtain ⟨⟨⟩,found,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,arg,done⟩ := unpack rest
  cases done
  exact ⟨_,_,_,rfl,KeyedTable.verify_iff.mp found,arg,rfl,rfl,rfl⟩

theorem error_fresh (h : Memory) :
    ∃ i, h.node i = none ∧ (raise h).1 = .throwValue (.object i) ∧
      (raise h).2.extra.error = some i :=
  ⟨_,Heap.allocate_fresh h KeyedTable.object,rfl,rfl⟩
end JsProof.Test262.KeyedGroup
