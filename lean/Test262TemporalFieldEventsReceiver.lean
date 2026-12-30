import Test262TemporalFieldEventsCheck

/-!
Install the observed own accessors and prove that the method still
resolves on the prototype. Branding only inspects the internal slot.
The proof is parametric in all getter and setter behavior, including
throwing callbacks and callbacks with arbitrary heap effects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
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

/-- IDs of opaque accessor bodies in the supplied call environment.
No body is invoked in either successful lookup or the retry. -/
abbrev Handlers := String → (ObjectId × ObjectId)

def install (proto : ObjectId) (ns : List Nat) (h : Handlers) : Object :=
  let base : Object := {prototype := some proto}
  if ns.isEmpty then base else
    Read.observedKeys.foldl (fun obj name =>
      obj.put (key name) (.accessor (some (h name).1) (some (h name).2) false false)) base

theorem prototype (proto ns h) : (install proto ns h).prototype = some proto := by
  unfold install
  split <;> rfl

theorem misses (proto ns h) : (install proto ns h).own (key "with") = none := by
  unfold install
  split <;> rfl

def Hold (r : Realm) (v : Payload) (id : ObjectId) (ns : List Nat)
    (h : Handlers) (w : World S) :=
  w.heap.node id = some (install (r.prototype v.family) ns h) ∧ w.internal id = some v

variable {S : Type} {w t : World S} {r : Realm} {f : Family} {v : Payload} {ns : List Nat}
  {h : Handlers} {id : ObjectId} {q : Option Instance}

theorem Hold.later (recv : Hold r v id ns h w) (pres : w.extendsHeap t) :
    Hold r v id ns h t := by
  obtain ⟨node,slot⟩ := pres.2 _ _ recv.1
  exact ⟨node,slot.trans recv.2⟩

theorem Hold.lookup (recv : Hold r v id ns h w) (eq : v.family = f)
    (live : Live r ⟨f,.withFields⟩ w) :
    MemberLookup r ⟨f,.withFields⟩ w id ∧ (∀ args, Enters ⟨f,.withFields⟩ w id args) := by
  have brand : w.slots id f = true := by
    rw [World.slots,recv.2]
    exact decide_eq_true eq
  obtain ⟨o,base,own⟩ := live.method
  change w.heap.node (r.prototype f) = some o at base
  have parent := prototype (r.prototype v.family) ns h
  rw [← eq] at base
  exact ⟨fun _ => ⟨_,Search.parent recv.1 (misses ..) parent (.own base own),Objects.Read.data⟩,
    fun args _ k => Objects.Temporal.accepted brand args w.heap k⟩

/-- The initial constructor and the six optional DefineProperty steps
share one fresh ID. Their net effect is one allocation with new own
properties, the original prototype and the original payload. -/
inductive Setup (strict : Bool) (r : Realm) (h : Handlers) (w : World S) (f : Family) :
    Option Instance → ObjectId → World S → Prop where
  | factory : Setup strict r h w f none 0 w
  | update {i : Instance} {id u v} :
      New r w i.input id u → u.internal id = some v →
      observed i.observed v = true → Bound strict "instance" (.object id) →
      Setup strict r h w f (some i) id
        (w.push (install (r.prototype f) i.observed h) (some v))

inductive Available (r : Realm) (h : Handlers) (w : World S) (f : Family) (id : ObjectId) :
    Option Instance → Prop where
  | factory : Available r h w f id none
  | update {i : Instance} {v} : i.input.evaluate = some v → v.family = f →
      Hold r v id i.observed h w → Available r h w f id (some i)

theorem Available.later (a : Available r h w f id q) (more : w.extendsHeap t) :
    Available r h t f id q := by
  cases a with
  | factory => exact .factory
  | update hit eq recv => exact .update hit eq (recv.later more)

theorem prepare (strict : Bool) (r : Realm) (h : Handlers) (w : World S) (ok : Start f q) :
    ∃ id a, Setup strict r h w f q id a ∧ Available r h a f id q ∧ w.extendsHeap a := by
  cases ok with
  | factory => exact ⟨_,_,.factory,.factory,World.unchanged _⟩
  | @update i v hit valid eq obs =>
    obtain ⟨j,u,allocated,state⟩ := World.created w r.prototype (v := v) valid.2.2.2
    have same := allocated
    rw [World.create,ite_eq_left state.1] at same
    cases same
    obtain ⟨_,node,slot,more⟩ := w.push_state (install (r.prototype f) i.observed h) (some v)
    exact ⟨_,_,.update ⟨v,hit,valid,allocated,state⟩ state.2.2.2.1 obs (bound _ _ _),
      .update hit eq ⟨by rw [eq]; exact node,slot⟩,more⟩

end JsProof.Test262.TemporalFieldEvents
