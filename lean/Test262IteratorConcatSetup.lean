import Test262IteratorConcatCallbacks

/-!
Object literal allocation installs receiver-indexed methods. A reference
inside @@iterator reads its lexical binding at the time the method runs.
A concat expression installs a fresh frame after evaluating its argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)

def assignLocal (s : State) (b : Binding) (x : String) (v : V) : Option State := do
  let writable ← reserve s.heap b x
  return {s with heap := setLocal s.heap x writable v}

theorem assigned {s b x v t} (ok : assignLocal s b x v = some t) :
    ∃ canWrite, reserve s.heap b x = some canWrite ∧
      t = {s with heap := setLocal s.heap x canWrite v} ∧
      localValue t.heap x = some v := by
  obtain ⟨w,hit,eq⟩ := unpack ok
  cases eq
  refine ⟨_,hit,rfl,?_⟩
  change (do let (_,v) ← ((x,w,v)::(data s.heap).locals).lookup x;return v) = some v
  have same : (x == x) = true := decide_eq_true rfl
  rw [List.lookup_cons,same]
  rfl

def install (s : State) (owner : ObjectId) (code : Code) : ObjectId × State :=
  let (id,h) := s.heap.allocate func
  (id,{s with heap := h,entries := (id,owner,code)::s.entries})

theorem installed_method (s : State) (owner : ObjectId) (code : Code) :
    let a := install s owner code
    s.heap.node a.1 = none ∧ a.2.entries.lookup a.1 = some (owner,code) := by
  refine ⟨s.heap.allocate_fresh {},?_⟩
  change ((s.heap.nodes.length,owner,code)::s.entries).lookup s.heap.nodes.length = _
  have same : (s.heap.nodes.length == s.heap.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

def addReturn (s : State) (id : ObjectId) (o : Object) : Return → Object × State
  | .absent => (o,s)
  | .plain v => (o.put returnKey (.fresh (.primitive v)),s)
  | .method body =>
    let (f,t) := install s id (.operation body)
    (o.put returnKey (.fresh (.object f)),t)

def make (s : State) (d : SourceObject) : ObjectId × State :=
  let (i,h) := s.heap.allocate {}
  let (fn,t) := install {s with heap := h} i (.operation d.next)
  let proto : Object := {prototype := some root,properties := [(nextKey,.fresh (.object fn))]}
  let (o,u) := addReturn t i proto d.close
  (i,{u with heap := u.heap.setNode i o})

def wrap (s : State) (code : Code) : ObjectId × State :=
  let (i,h) := s.heap.allocate {}
  let (fn,t) := install {s with heap := h} i code
  let o : Object := {prototype := some root,properties := [(iteratorKey,.fresh (.object fn))]}
  (i,{t with heap := t.heap.setNode i o})

def args (s : State) : Target → Option (List V × State)
  | .empty => some ([],s)
  | .localVar => do return ([← localValue s.heap "iterable"],s)
  | .inline x =>
    let (i,t) := wrap s (.iterable x)
    some ([.object i],t)

def create (s : State) (b : Binding) (x : String) (target : Target) : Option State := do
  guard (installed s.heap)
  let (vs,t) ← args s target
  let (session,h) ← begin (actions t) t.heap vs
  assignLocal {t with heap := h,current := some session} b x (.object session.id)

def Created (s z : State) (b : Binding) (x : String) (target : Target) :=
  installed s.heap = true ∧ ∃ vs t session h, args s target = some (vs,t) ∧
    begin (actions t) t.heap vs = some (session,h) ∧
    assignLocal {t with heap := h,current := some session} b x (.object session.id) = some z

theorem create_iff {s b x target z} : create s b x target = some z ↔ Created s z b x target := by
  constructor
  · intro ok
    obtain ⟨_,yes,rest⟩ := unpack ok
    obtain ⟨⟨vs,t⟩,got,rest⟩ := unpack rest
    obtain ⟨⟨session,h⟩,ran,rest⟩ := unpack rest
    exact ⟨guarded yes,_,_,_,_,got,ran,rest⟩
  · rintro ⟨yes,_,_,_,_,got,ran,last⟩
    have valid : (guard (installed s.heap) : Option Unit) = some () := by rw [yes];rfl
    exact repack valid (repack got (repack ran last))

def valid (s : State) (name : String) : Option Session := do
  let session ← s.current
  guard (decide (localValue s.heap name = some (.object session.id)))
  return session

theorem active {s name session} (ok : valid s name = some session) :
    s.current = some session ∧ localValue s.heap name = some (.object session.id) := by
  obtain ⟨_,hit,rest⟩ := unpack ok
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  exact ⟨hit,of_decide_eq_true (guarded yes)⟩
end JsProof.Test262.IteratorConcat
