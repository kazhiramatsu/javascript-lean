import Test262TemporalIntlCalendarSyntax

/-!
One realm contains the two Intl constructors, the Temporal method,
and distinct TypeError and RangeError constructors. The sample world
witnesses each dispatch path without assuming the heap exists.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)

structure Intrinsics where
  errors : TypeErrorInfo
  intl : ObjectId
  construct : Service → ObjectId
  proto : Service → ObjectId

def holder (r : Realm) (s : Site) :=
  if s.method.instanceCall then r.prototype s.family else r.ctor

structure Clean (r : Realm) (w : World S) : Prop where
  absent : ∃ o, w.heap.node r.objectProto = some o ∧ o.own (key "largestUnit") = none ∧
    o.prototype = none

theorem Clean.later {r : Realm} {w t : World S} (h : Clean r w) (e : w.extendsHeap t) :
    Clean r t := by
  obtain ⟨o,node,props⟩ := h.absent
  exact ⟨o,(e.2 _ _ node).1,props⟩

structure Live (r : Realm) (a : Intrinsics) (s : Site) (w : World S) : Prop where
  clean : Clean r w
  owner : ValueSlot w.heap r.root s.family.name r.ctor
  prototype : PrototypeSlot w.heap r.ctor (r.prototype s.family)
  method : ValueSlot w.heap (holder r s) s.method.name r.fn
  callable : r.calls r.fn = true
  ctor : r.calls r.ctor = true
  error : ErrorReady r a.errors w
  intl : ∀ f : Service, ValueSlot w.heap a.intl f.name (a.construct f)
  proto : ∀ f : Service, PrototypeSlot w.heap (a.construct f) (a.proto f)
  create : ∀ f : Service, r.calls (a.construct f) = true

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {a : Intrinsics}

theorem Live.later (h : Live r a s w) (e : w.extendsHeap t) : Live r a s t :=
  ⟨h.clean.later e,TemporalBrand.keeps e h.owner,TemporalBrand.keeps e h.prototype,
    TemporalBrand.keeps e h.method,h.callable,h.ctor,⟨TemporalBrand.keeps e h.error.1,h.error.2⟩,
    fun f => TemporalBrand.keeps e (h.intl f),fun f => TemporalBrand.keeps e (h.proto f),h.create⟩

theorem Live.path (h : Live r a s w) (strict : Bool) :
    Resolved strict w.heap r.root r.fn s.target := by
  apply resolved
  have m := h.method
  unfold Site.target
  unfold holder at m
  cases k : s.method.instanceCall with
  | true => rw [k] at m; exact .member h.owner h.prototype m
  | false => rw [k] at m; exact .method h.owner m

theorem Live.lookup {i} (h : Live r a s w) (obj : Ready r w s.family i)
    (receiver : s.method.instanceCall = true) :
    ∀ call, Get call w.heap i (key s.method.name) (.object i) 2 (.normal (.object r.fn),w.heap) := by
  obtain ⟨_,_,_,_,node⟩ := obj
  have m := h.method
  rw [holder,receiver] at m
  obtain ⟨_,base,own⟩ := m
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Sample
open TemporalBuiltin.Example (box owner)

def realm : Realm :=
  ⟨⟨0,1,2,3,fun _ => 4,5,fun i => [3,5,7,9,11,13].contains i⟩,6,7⟩

def intl : Intrinsics :=
  ⟨⟨8,9⟩,10,(fun | .formatter => 11 | .locale => 13),(fun | .formatter => 12 | .locale => 14)⟩

def ctor (s : Site) : Object :=
  if s.method.instanceCall then owner 4 else
    (owner 4).put (key s.method.name) (.data (.object 5) true false true)

def services := (box "DateTimeFormat" 11).put (key "Locale") (.data (.object 13) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{},{},ctor s,box s.method.name 5,{},box "constructor" 7,{},
    box "constructor" 9,{},services,owner 12,{},owner 14,{}],()⟩,fun _ => none,0⟩

theorem distinct (m : Method) : key "prototype" ≠ key m.name := by cases m <;> decide

theorem live (s : Site) : Live realm intl s (world s) := by
  refine ⟨⟨{},rfl,rfl,rfl⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,rfl,
    ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩,?_,?_,?_⟩
  · unfold ctor
    cases k : s.method.instanceCall with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s.method)]
      rfl
  · unfold holder
    cases k : s.method.instanceCall with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,k]
      exact Object.own_put _ _ _
  · intro f
    cases f <;> exact ⟨services,rfl,rfl⟩
  · intro f
    cases f <;> exact ⟨_,rfl,rfl⟩
  · intro f
    cases f <;> rfl

end Sample

end JsProof.Test262.TemporalIntlCalendar
