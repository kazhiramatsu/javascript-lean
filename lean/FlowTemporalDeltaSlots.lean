import FlowTemporalCivilDifference
import FlowTemporalAccessorInput
import FlowTemporalInvalidMember
import Test262TemporalDelta

/-!
Shared operand and result allocation for since/until calls. A fresh
instance is separately branded and carries its payload at the new object
identity. Lookup never substitutes a syntactic operand for a heap slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalInvalidComposition (ready ready_iff test_step)

def stored (i : ObjectId) (value : Payload) : Code S Unit :=
  .read fun w => ensure (decide (w.internal i = some value))

theorem stored_iff {value : Payload} :
    Runs sys (stored i value) w () t ↔ w.internal i = some value ∧ w = t := by
  rw [stored,Runs.read_iff,ensure_iff,decide_eq_true_eq]

theorem slot_step {value : Payload} {next : Code S Unit} :
    Runs sys (seq (stored i value) next) w () t ↔
      w.internal i = some value ∧ Runs sys next w () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,get,more⟩
    obtain ⟨hit,rfl⟩ := stored_iff.mp get
    exact ⟨hit,more⟩
  · exact fun ⟨hit,more⟩ => ⟨_,stored_iff.mpr ⟨hit,rfl⟩,more⟩

def holder (r : TemporalInvalid.Realm) (a : Point) (i : ObjectId) : Code S Unit :=
  seq (ready r a.payload.family i) (stored i a.payload)

theorem held_iff : Runs sys (holder r a i) w () t ↔ Held r w a i ∧ w = t := by
  rw [holder,seq_iff]
  constructor
  · rintro ⟨_,ok,found⟩
    obtain ⟨good,rfl⟩ := ready_iff.mp ok
    obtain ⟨hit,rfl⟩ := stored_iff.mp found
    exact ⟨⟨good,hit⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,ready_iff.mpr ⟨h.ready,rfl⟩,stored_iff.mpr ⟨h.slot,rfl⟩⟩

theorem valid (h : Held r w a i) : a.payload.valid = true := by
  obtain ⟨_,found,_,ok,_⟩ := h.ready
  cases Option.some.inj (h.slot.symm.trans found)
  exact ok

def pair (r : TemporalInvalid.Realm) (a b : Point) (i j : ObjectId) : Code S Unit :=
  seq (holder r a i) <| seq (holder r b j)
    (ensure (decide (a.payload.family = b.payload.family ∧ a.offset = 0 ∧ b.offset = 0)))

theorem pair_iff : Runs sys (pair r a b i j) w () t ↔ Pair r w a b i j ∧ w = t := by
  rw [pair,seq_iff]
  constructor
  · rintro ⟨_,left,tail⟩
    obtain ⟨l,rfl⟩ := held_iff.mp left
    obtain ⟨_,right,test⟩ := seq_iff.mp tail
    obtain ⟨h,rfl⟩ := held_iff.mp right
    obtain ⟨ok,rfl⟩ := ensure_iff.mp test
    have yes := of_decide_eq_true ok
    exact ⟨⟨l,h,yes.1,yes.2⟩,rfl⟩
  · rintro ⟨ctx,rfl⟩
    exact ⟨_,held_iff.mpr ⟨ctx.left,rfl⟩,seq_iff.mpr ⟨_,held_iff.mpr ⟨ctx.right,rfl⟩,
      ensure_iff.mpr ⟨decide_eq_true ⟨ctx.same,ctx.global⟩,rfl⟩⟩⟩

def spawn (r : TemporalInvalid.Realm) (p : Point) : Code S ObjectId :=
  TemporalFields.create r.prototype p.payload

theorem spawn_iff : Runs sys (spawn r a) w i t ↔ Created r w a i t :=
  TemporalFields.create_iff

theorem after_create (h : Created r w a i t) : w.extendsHeap t ∧ Held r t a i := by
  obtain ⟨_,valid,_,node,slot,_,_,later⟩ := h
  exact ⟨later,⟨⟨_,slot,rfl,valid,node⟩,slot⟩⟩

def copy (r : TemporalInvalid.Realm) (b : Point) : Code S Unit :=
  (spawn r b).bind fun j => holder r b j

theorem copy_iff : Runs sys (copy r b) w () t ↔ operand r w b t := by
  rw [copy,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,fresh,got⟩
    obtain ⟨held,rfl⟩ := held_iff.mp got
    exact ⟨_,spawn_iff.mp fresh,held⟩
  · rintro ⟨_,fresh,held⟩
    exact ⟨_,_,spawn_iff.mpr fresh,held_iff.mpr ⟨held,rfl⟩⟩

theorem after_copy (h : operand r w b t) : w.extendsHeap t := by
  obtain ⟨_,fresh,_⟩ := h
  exact (after_create fresh).1

end JsProof.Test262.TemporalDeltaComposition
