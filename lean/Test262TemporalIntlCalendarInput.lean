import Test262TemporalIntlCalendarRealm

/-!
The request is new Intl.DateTimeFormat or new Intl.Locale with
language "en" and an ISO calendar option. The host boundary is successful
standard Intl construction. Track every ordinary object, prototype and
array literal needed for the resulting calendar conversion.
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

open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

def iso : V := .primitive (.text (ascii "iso8601"))

def request (r : Realm) :=
  ({prototype := some r.objectProto} : Object).put (key "calendar") (.data iso true true true)

structure ServiceObject (a : Intrinsics) (f : Service) (w : World S) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (a.proto f)}
  internal : w.internal i = none

/-- Successful Intl construction is projected onto prototype and brand.
No claim about an implementation's chosen calendar or time zone follows. -/
structure Construct (r : Realm) (a : Intrinsics) (f : Service) (w : World S) (i : ObjectId)
    (t : World S) : Prop where
  constructor : Reads w.heap a.intl (key f.name) (.object (a.construct f))
  callable : r.calls (a.construct f) = true
  options : ∃ j u, j = w.heap.nodes.length ∧ u = w.push (request r) none ∧
    Reads u.heap j (key "calendar") iso ∧
    Reads u.heap (a.construct f) (key "prototype") (.object (a.proto f)) ∧
    i = u.heap.nodes.length ∧ t = u.push {prototype := some (a.proto f)} none
  fresh : w.heap.node i = none
  result : ServiceObject a f t i

def components (f : Service) (i : ObjectId) : List V := [f.label,.object i]

structure Row (r : Realm) (a : Intrinsics) (f : Service) (w : World S) (i j : ObjectId)
    (t : World S) : Prop where
  elements : ∃ u, Construct r a f w i u ∧ TemporalTypes.Literal r u (components f i) j t
  object : ServiceObject a f t i
  access : Available t j 2 0 (components f i)

variable {S : Type} {r : Realm} {a : Intrinsics} {s : Site} {f : Service}
  {w u t : World S} {i j : ObjectId}

theorem ServiceObject.later (h : ServiceObject a f w i) (e : w.extendsHeap t) :
    ServiceObject a f t i := ⟨(e.2 _ _ h.node).1,(e.2 _ _ h.node).2.trans h.internal⟩

theorem construct (h : Live r a s w) (f : Service) :
    ∃ i t, Construct r a f w i t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_,wu⟩ := World.push_state w (request r) none
  obtain ⟨fresh,result,empty,ut⟩ :=
    World.push_state (w.push (request r) none) {prototype := some (a.proto f)} none
  have before : w.heap.node (w.push (request r) none).heap.nodes.length = none := by
    cases found : w.heap.node (w.push (request r) none).heap.nodes.length with
    | none => rfl
    | some o => cases fresh.symm.trans (wu.2 _ _ found).1
  refine ⟨_,_,⟨HasSlot.read (h.intl f),h.create f,⟨_,_,rfl,rfl,?_,
    HasSlot.read ((h.later wu).proto f),rfl,rfl⟩,before,⟨result,empty⟩⟩,World.append wu ut⟩
  exact IntrinsicOwn.reads node (Object.own_put _ _ _)

theorem row (h : Live r a s w) (f : Service) :
    ∃ i j t, Row r a f w i j t ∧ w.extendsHeap t := by
  obtain ⟨i,u,create,wu⟩ := construct h f
  obtain ⟨j,t,literal,seen,ut⟩ := TemporalTypes.literal (vs := components f i) r u (show 2 ≤ Arrays.maxLength by decide)
  exact ⟨i,j,t,⟨⟨u,create,literal⟩,create.result.later ut,seen⟩,World.append wu ut⟩

end JsProof.Test262.TemporalIntlCalendar
