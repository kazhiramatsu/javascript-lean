import Test262TemporalZonedEventsCheck

/-!
Resolve all four ordinary properties. Only compare is static.
The prototype lookup uses the new zoned receiver and is independent
of the supplied getter behaviors. A concrete world witnesses the
method slot, prototype link and callability premises.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)
open TemporalFieldEvents (Resolved present)
open TemporalBuiltin (PrototypeSlot ValueSlot)

def base (r : Realm) (s : Action) :=
  if s.proto then r.prototype .zonedDateTime else r.ctor

structure Context (r : Realm) (s : Action) (w : World S) : Prop where
  first : ValueSlot w.heap r.root "ZonedDateTime" r.ctor
  second : PrototypeSlot w.heap r.ctor (r.prototype .zonedDateTime)
  slot : ValueSlot w.heap (base r s) s.name r.fn
  callable : r.calls r.fn = true

variable {S : Type} {r : Realm} {s : Action} {w t : World S} {id : ObjectId}

theorem Context.preserved (c : Context r s w) (g : w.extendsHeap t) : Context r s t :=
  ⟨TemporalBrand.keeps g c.first,TemporalBrand.keeps g c.second,TemporalBrand.keeps g c.slot,
    c.callable⟩

theorem Context.resolved (c : Context r s w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target := by
  apply TemporalBuiltin.resolved
  have method := c.slot
  unfold Action.target
  unfold base at method
  cases h : s.proto with
  | true => rw [h] at method; exact .member c.first c.second method
  | false => rw [h] at method; exact .method c.first method

def Member (r : Realm) (s : Action) (w : World S) (id : ObjectId) :=
  ∀ call, Get call w.heap id (key s.name) (.object id) 2 (.normal (.object r.fn),w.heap)

theorem lookup (c : Context r s w) (yes : s.proto = true)
    (recv : Ready r w .zonedDateTime id) : Member r s w id := by
  obtain ⟨_,_,_,_,node⟩ := recv
  have method := c.slot
  rw [base,yes] at method
  obtain ⟨_,holder,own⟩ := method
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own holder own),Objects.Read.data⟩

namespace Example
open TemporalInvalid.Example (box realm)

def ctor (s : Action) : Object :=
  let c := TemporalBuiltin.Example.owner 4
  if s.proto then c else c.put (key s.name) (.data (.object 5) true false true)

def world (s : Action) : World Unit :=
  ⟨⟨[box "ZonedDateTime" 3,{}, {},ctor s,box s.name 5,{},box "constructor" 7,{}],()⟩,
    fun _ => none,0⟩

theorem distinct (s : Action) : key "prototype" ≠ key s.name := by cases s <;> simp only [Action.name] <;> decide

theorem live (s : Action) : Context realm s (world s) := by
  refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl⟩
  · unfold ctor
    cases h : s.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s)]
      rfl
  · unfold base
    cases h : s.proto with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

end Example

end JsProof.Test262.TemporalZonedEvents
