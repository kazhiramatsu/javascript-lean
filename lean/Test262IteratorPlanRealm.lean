import Test262IteratorPlanRead

/-!
Fresh ordinary objects with real prototype links for each declared
class and inherited iterator method. The intrinsic slice exposes just
the reachable data properties. The abstract iterator constructor rejects
direct new but allows default derived construction with its own prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration (Record Demand)

def Method.label : Method → String
  | .drop => "drop"
  | .every => "every"
  | .filter => "filter"
  | .find => "find"
  | .flatMap => "flatMap"
  | .forEach => "forEach"
  | .map => "map"
  | .reduce => "reduce"
  | .some => "some"
  | .take => "take"
  | .toArray => "toArray"

theorem Method.roundTrip (m : Method) : Method.ofName m.label = Option.some m := by
  cases m <;> rfl

def Method.id : Method → ObjectId
  | .drop => 1
  | .every => 2
  | .filter => 3
  | .find => 4
  | .flatMap => 5
  | .forEach => 6
  | .map => 7
  | .reduce => 8
  | .some => 9
  | .take => 10
  | .toArray => 11

def methods : List Method :=
  [.drop,.every,.filter,.find,.flatMap,.forEach,.map,.reduce,.some,.take,.toArray]

def iterProto : ObjectId := 0
def iterCtor : ObjectId := 12

def hidden (fn : ObjectId) := Descriptor.data (.object fn) true false true

def builtin : Object := {properties := methods.map (fun m => (key m.label,hidden m.id))}

def ctorObject (p : ObjectId) (base : Option ObjectId) : Object :=
  {prototype := base, properties := [(key "prototype",.data (.object p) false false false)]}

inductive Code where
  | next (body : Body)
  | finish (body : Closer)
  | property (self : ObjectId) (checksDone : Bool) (error : String)

inductive Event where
  | getNext | callNext | getValue | getDone | callReturn
  deriving Repr, DecidableEq

structure Registers where
  errors : List (String × ObjectId) := []
  code : List (ObjectId × Code) := []
  counter : Option Number := none
  invalid : Bool := false
  active : Option ObjectId := none
  trace : List Event := []

abbrev Memory := Heap Registers
abbrev Response := Outcome Registers V

def staticRead {S : Type} (h : Heap S) (i : ObjectId) (k : Key) : Option V := do
  let some ⟨_,.data v _ _ _⟩ ← search h i k h.nodes.length | none
  return v

theorem static_get {S : Type} {h : Heap S} {i k v}
    (ok : staticRead h i k = some v) (ops : Calls S) :
    Get ops h i k (.object i) h.nodes.length (.normal v,h) := by
  unfold staticRead at ok
  obtain ⟨hit,found,rest⟩ := unpack ok
  cases hit with
  | none => cases rest
  | some f =>
    obtain ⟨owner,desc⟩ := f
    cases desc with
    | accessor => cases rest
    | data =>
      cases rest
      exact ⟨_,search_iff.mpr found,.data⟩

def prototype (h : Memory) (target : ObjectId) : Option ObjectId := do
  let .object p ← staticRead h target (key "prototype") | none
  return p

def makeClass (h : Memory) (base : Option ObjectId) (o : Object) : ObjectId × Memory :=
  let cls := h.nodes.length
  let (_,h) := h.allocate (ctorObject (cls+1) base)
  let (_,h) := h.allocate (o.put (key "constructor") (hidden cls))
  (cls,h)

def errorClass (h : Memory) (base : Option ObjectId) (p : Option ObjectId)
    (x : String) : Memory :=
  let (cls,t) := makeClass h base {prototype := p}
  {t with extra := {t.extra with errors := (x,cls)::t.extra.errors}}

def initial : Memory :=
  let root : Memory :=
    ⟨builtin::(List.replicate 11 {}) ++ [ctorObject iterProto none],{}⟩
  let root := errorClass root none none "Error"
  let root := errorClass root none none "Test262Error"
  errorClass root (some 13) (some 14) "TypeError"

def instanceOf (h : Memory) (ctor : ObjectId) : Option (ObjectId × Memory) := do
  let p ← prototype h ctor
  return h.allocate {prototype := some p}

/-- Only successful derived construction is admitted in this profile.
Direct construction instead throws, captured by allocateIterator below. -/
def construct (h : Memory) (target : ObjectId) : Option (ObjectId × Memory) :=
  if target = iterCtor then none else instanceOf h target

def allocateIterator (h : Memory) (target : ObjectId) : Option (Outcome Registers ObjectId) := do
  if target = iterCtor then return (.typeError,h)
  let (id,h) ← construct h target
  return (.normal id,h)

theorem rejects_base (h : Memory) : allocateIterator h iterCtor = some (.typeError,h) := rfl

theorem derived {h target i t} (ok : construct h target = some (i,t)) :
    target ≠ iterCtor ∧
    ∃ p, staticRead h target (key "prototype") = some (.object p) ∧
      h.node i = none ∧ t.node i = some {prototype := some p} := by
  rw [construct] at ok
  split at ok
  · cases ok
  next other =>
    obtain ⟨p,look,fresh⟩ := unpack ok
    obtain ⟨a,get,eq⟩ := unpack look
    cases a with
    | object id =>
      cases eq
      cases fresh
      exact ⟨other,p,get,h.allocate_fresh {prototype := some p},h.node_allocate {prototype := some p}⟩
    | _ => cases eq

structure State where
  heap : Memory := initial
  classes : List (String × ObjectId) := [("Iterator",iterCtor)]
  bindings : List (String × Bool) := []
  receivers : List (String × Option ObjectId) := []

def install (h : Memory) (c : Code) : ObjectId × Memory :=
  let (i,t) := h.allocate {}
  (i,{t with extra := {t.extra with code := (i,c)::t.extra.code}})

def makeBody (h : Memory) (o : Object) : Option Body → Memory × Object
  | none => (h,o)
  | some b =>
    let (fn,t) := install h (.next b)
    let d := match b with
      | .getter _ => Descriptor.accessor (some fn) none false true
      | _ => hidden fn
    (t,o.put nextKey d)

def makeClose (h : Memory) (o : Object) : Option Closer → Memory × Object
  | none => (h,o)
  | some b =>
    let (fn,t) := install h (.finish b)
    (t,o.put returnKey (hidden fn))

def subclass (s : State) (d : Definition) : Option State := do
  guard ((s.classes.lookup d.name).isNone)
  let parent ← s.classes.lookup d.parent
  let p ← prototype s.heap parent
  let (h,o) := makeBody s.heap {prototype := some p} d.next
  let (h,o) := makeClose h o d.close
  let (cls,h) := makeClass h (some parent) o
  return {s with heap := h,classes := (d.name,cls)::s.classes}

def extendError (s : State) (x : String) : Option State := do
  guard ((s.heap.extra.errors.lookup x).isNone)
  let err ← s.heap.extra.errors.lookup "Error"
  let p ← prototype s.heap err
  return {s with heap := errorClass s.heap (some err) (some p) x}
end JsProof.Test262.IteratorPlan
