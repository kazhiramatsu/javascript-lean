import Test262TemporalOffsetMismatchZoned

/-!
Initialize exactly one peer before the bag except for static from.
An optional string repeats both calls after the last object case.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict later : Bool} {v : V} {x y : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : Action} {fn : ObjectId} {obj : CivilBag}

open TemporalOffsetTypes (Built)

def Initial (strict : Bool) (r : Realm) (a : Action) (x : Text)
    (w : World S) (i : ObjectId) (t : World S) :=
  (a = .create ∧ w = t) ∨ (a ≠ .create ∧ ∃ pt, Built strict r (.zoned a) w (peer x) pt i t)

theorem initial (strict : Bool) (h : Home r te fn (.zoned a) w)
    (ok : a ≠ .create → (TemporalRound.prepare (peer x)).isSome = true) :
    ∃ i t, Initial strict r a x w i t ∧ (a ≠ .create → Peer r i t) ∧ w.extendsHeap t := by
  by_cases eq : a = .create
  · exact ⟨0,w,.inl ⟨eq,rfl⟩,fun ne => (ne eq).elim,World.unchanged _⟩
  cases hit : TemporalRound.prepare (peer x) with
  | none => have ok := ok eq; rw [hit] at ok;cases ok
  | some pt =>
    obtain ⟨i,t,made,held,ext⟩ := TemporalOffsetTypes.build strict h rfl hit
    have c := TemporalRound.converted hit
    exact ⟨_,_,.inr ⟨eq,pt,made⟩,fun _ => ⟨_,held,c.family,c.valid⟩,ext⟩

def Zoned (strict : Bool) (r : Realm) (fn : ObjectId) (a : Action)
    (obj : CivilBag) (opt : Option Text) (w z : World S) :=
  ∃ i u t, Initial strict r a obj.zone w i u ∧ BagCalls strict r a fn i obj u t ∧
    match opt with
    | none => t = z
    | some x => a = .create ∧ StringCalls strict r fn x t z

theorem zoned (strict : Bool) (h : Home r te fn (.zoned a) w)
    (ok : check (.zoned a obj opt) = true) :
    ∃ z, Zoned strict r fn a obj opt w z ∧ w.extendsHeap z := by
  obtain ⟨bag,extra⟩ := Bool.and_eq_true_iff.mp ok
  have needed : a ≠ .create → (TemporalRound.prepare (peer obj.zone)).isSome = true := by
    intro ne
    rw [ite_eq_right ne] at extra
    exact (Bool.and_eq_true_iff.mp extra).2
  obtain ⟨i,u,start,bound,wu⟩ := initial strict h needed
  obtain ⟨t,calls,ut⟩ := bagCalls strict (h.keep wu) bound bag
  have wt := World.append wu ut
  cases opt with
  | none => exact ⟨_,⟨_,_,_,start,calls,rfl⟩,wt⟩
  | some x =>
    by_cases eq : a = .create
    · subst a
      rw [ite_eq_left rfl] at extra
      obtain ⟨z,rest,tz⟩ := stringCalls strict (h.keep wt) (x := x) extra
      exact ⟨_,⟨_,_,_,start,calls,rfl,rest⟩,World.append wt tz⟩
    · rw [ite_eq_right eq] at extra
      cases (Bool.and_eq_true_iff.mp extra).1

end JsProof.Test262.TemporalOffsetMismatch
