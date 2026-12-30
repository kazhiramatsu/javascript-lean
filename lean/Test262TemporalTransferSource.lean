import Test262TemporalTransferRealm

/-!
A constructor call takes its primitive arguments directly. Every
instance method shares one previously constructed receiver whose brand,
prototype and stored value survive all later calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

def Receiver (r : Realm) (m : Method) (v : Option Payload) (i : ObjectId) (w : World S) :=
  ready m v = true ∧ (m.constructor = false →
    TemporalInvalid.Ready r w m.owner i ∧ w.internal i = v)

inductive Prepared (s : Bool) (r : Realm) (p : Program) (w : World S) :
    Option Payload → ObjectId → World S → Prop where
  | constructor : p.source = none → p.method.constructor = true →
      Prepared s r p w none r.ctor w
  | receiver : p.source = some b → b.evaluate = some v → b.Valid v →
      TemporalBuiltin.Resolved s w.heap r.root r.ctor (.ctor p.method.owner.name) →
      w.create r.prototype v = some (i,t) → w.Created r.prototype v i t →
      TemporalBuiltin.Bound s "instance" i → Prepared s r p w (some v) i t

variable {S : Type} {w t u : World S} {r : Realm} {e : Endpoints} {m : Method}
  {s : Bool} {p : Program} {v : Option Payload} {i j : ObjectId} {x : Text}

theorem Receiver.later (src : Receiver r m v i w) (pres : w.extendsHeap t) :
    Receiver r m v i t := by
  refine ⟨src.1,fun k => ?_⟩
  obtain ⟨h,slot⟩ := src.2 k
  refine ⟨h.preserved pres,?_⟩
  obtain ⟨_,_,_,_,node⟩ := h
  exact (pres.2 _ _ node).2.trans slot

theorem Receiver.method (src : Receiver r m v i w) (live : Live r e m w)
    (use : m.constructor = false) :
    ∀ call, Get call w.heap i (key m.name) (.object i) 2 (.normal (.object r.fn),w.heap) := by
  obtain ⟨⟨_,_,_,_,node⟩,_⟩ := src.2 use
  obtain ⟨_,base,own⟩ := live.member use
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

theorem ready_owner {a : Payload} (ok : ready m (some a) = true) :
    a.family = m.owner ∧ a.valid = true := by
  cases m <;> simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok <;>
    first | exact ok | cases ok

theorem initializeSource (s : Bool) (live : Live r e p.method w) (ok : p.initial = some v) :
    ∃ i t, Prepared s r p w v i t ∧ Receiver r p.method v i t ∧ w.extendsHeap t := by
  unfold Program.initial at ok
  cases b : p.source with
  | none =>
    rw [b] at ok
    by_cases c : ready p.method none = true
    · change (guard (ready p.method none = true) >>= fun _ => some none) = some v at ok
      rw [guard,ite_eq_left c] at ok
      cases ok
      have yes : p.method.constructor = true := by
        cases h : p.method <;> rw [h] at c <;> first | rfl | cases c
      exact ⟨_,_,.constructor b yes,⟨c,fun no => by rw [yes] at no; cases no⟩,World.unchanged _⟩
    · change (guard (ready p.method none = true) >>= fun _ => some none) = some v at ok
      rw [guard,ite_eq_right c] at ok
      cases ok
  | some a =>
    rw [b] at ok
    dsimp only at ok
    cases eq : a.evaluate with
    | none => rw [eq] at ok; cases ok
    | some value =>
      rw [eq] at ok
      by_cases c : ready p.method (some value) = true
      · change (guard (ready p.method (some value) = true) >>= fun _ => some (some value)) = some v at ok
        rw [guard,ite_eq_left c] at ok
        cases ok
        obtain ⟨owner,valid⟩ := ready_owner c
        obtain ⟨j,t,made,stored⟩ := World.created w r.prototype valid
        have h : TemporalInvalid.Ready r t p.method.owner j :=
          ⟨value,stored.2.2.2.1,owner,valid,by rw [← owner]; exact stored.2.2.1⟩
        exact ⟨_,_,.receiver b eq (TemporalConstruct.valid eq)
          (TemporalBuiltin.resolved _ (.ctor live.first)) made stored
          (TemporalBuiltin.bound _ _ _),⟨c,fun _ => ⟨h,stored.2.2.2.1⟩⟩,stored.2.2.2.2.2.2⟩
      · change (guard (ready p.method (some value) = true) >>= fun _ => some (some value)) = some v at ok
        rw [guard,ite_eq_right c] at ok
        cases ok

end JsProof.Test262.TemporalTransfer
