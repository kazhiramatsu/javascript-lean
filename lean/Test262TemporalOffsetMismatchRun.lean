import Test262TemporalOffsetMismatchBagRun
import Test262TemporalOffsetMismatchDuration

/-!
All operands, copies and fresh exceptions share one heap. The pair
of Duration arguments is initialized once and reused.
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

open TemporalRelativeReject (Constructed)

def One (strict : Bool) (r : Realm) (fn : ObjectId) (m : Method) (e : Example)
    (w z : World S) :=
  ∃ i u, Constructed strict r w e.duration i u ∧
    DurationCall strict r fn i i m e.mode e.relativeTo u z

theorem one {e : Example} (strict : Bool) (h : Home r te fn (.relative m) w)
    (ok : e.valid m = true) : ∃ z, One strict r fn m e w z ∧ w.extendsHeap z := by
  simp only [Example.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨prep,align⟩,unit⟩,bad⟩ := ok
  obtain ⟨i,t,made,ready,wt⟩ := TemporalRelativeReject.create strict h.relative prep
  obtain ⟨z,call,tz⟩ := durationCall strict (h.keep wt) ⟨ready,ready⟩ align unit bad
  exact ⟨_,⟨_,_,made,call⟩,World.append wt tz⟩

def Calls (strict : Bool) (r : Realm) (fn : ObjectId) (w z : World S) : Program → Prop
  | .pair d e s u => ∃ i j a b t,
    Constructed strict r w d i a ∧ Constructed strict r a e j b ∧
    DurationCall strict r fn i j .compare .pair s b t ∧
    DurationCall strict r fn i j .compare .pair u t z
  | .sequence m d e => m ≠ .compare ∧ ∃ t, One strict r fn m d w t ∧
    match e with
    | some y => One strict r fn m y t z
    | none => t = z
  | .zoned a o s => Zoned strict r fn a o s w z

def Executed (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  Calls strict r fn w z p ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) r te fn (w : World S), Home r te fn p.entry w →
    ∃ z, Executed strict p r fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r te fn w h
  cases p with
  | pair d e s u =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨d1,d2⟩,bad⟩,other⟩ := ok
    change Home r te fn (.relative .compare) w at h
    obtain ⟨i,a,first,held,wa⟩ := TemporalRelativeReject.create strict h.relative d1
    obtain ⟨j,b,second,peer,ab⟩ := TemporalRelativeReject.create strict (h.keep wa).relative d2
    have both : Operands r b i j := ⟨held.more ab,peer⟩
    have wb := World.append wa ab
    obtain ⟨t,c,bt⟩ := durationCall (mode := .pair) strict (h.keep wb) both rfl rfl bad
    have wt := World.append wb bt
    obtain ⟨z,later,tz⟩ := durationCall (mode := .pair) strict (h.keep wt) (both.more bt) rfl rfl other
    exact ⟨_,⟨_,_,_,_,_,first,second,c,later⟩,World.append wt tz⟩
  | sequence m d e =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ne,first⟩,more⟩ := ok
    change Home r te fn (.relative m) w at h
    obtain ⟨t,c,wt⟩ := one strict h first
    cases e with
    | none => exact ⟨_,⟨ne,t,c,rfl⟩,wt⟩
    | some e =>
      obtain ⟨z,k,tz⟩ := one (e := e) strict (h.keep wt) more
      exact ⟨_,⟨ne,t,c,k⟩,World.append wt tz⟩
  | zoned a o s =>
    obtain ⟨z,c,wz⟩ := zoned strict h ok
    exact ⟨_,c,wz⟩

end JsProof.Test262.TemporalOffsetMismatch
