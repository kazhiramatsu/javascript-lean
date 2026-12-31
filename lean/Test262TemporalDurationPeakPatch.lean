import Test262TemporalDurationPeakRealm

/-!
Follow each explicit with call through three present zero fields, seven absent fields, and a new duration. Prove that replacing years, months and weeks preserves the normalized time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool}

open TemporalDurationReject (Made Access AnyField)
open TemporalTypes (durationKeys)

structure Patched (strict : Bool) (e : Env) (w : World S) (i : ObjectId)
    (d : Duration) (k : ObjectId) (t : World S) : Prop where
  initial : Stored e.base w i (.duration d)
  resolve : TemporalBuiltin.Resolved strict w.heap e.base.root e.withFn withSite.target
  lookup : MemberLookup e.patched withSite w i
  argument : ∃ j u, Made e.base e.objectFn w (.literal replacement) j u ∧
    Enters withSite u i [.object j] ∧ u.internal j = none ∧
    Access u j replacement durationKeys ∧ AnyField replacement durationKeys ∧
    Make e.base u (.duration (patch d)) k t
  fields : patch d = {d with years := 0,months := 0,weeks := 0}
  unchanged : (patch d).normalized = d.normalized
  different : k ≠ i
  kept : Stored e.base t i (.duration d)

theorem applyPatch (strict : Bool) (home : Context e m w)
    (slot : Stored e.base w i (.duration d)) (valid : (patch d).valid = true) :
    ∃ k t, Patched strict e w i d k t ∧ Stored e.base t k (.duration (patch d)) ∧
      w.extendsHeap t := by
  obtain ⟨j,u,made,record,wu⟩ := TemporalDurationReject.make e.base e.objectFn w (.literal replacement)
  obtain ⟨k,t,out,result,ut⟩ := make_duration e.base u valid
  have ext := World.append wu ut
  have ready : TemporalInvalid.Ready e.patched w withSite.family i := slot.ready
  have read : Access u j replacement durationKeys :=
    TemporalDurationReject.access record (home.keep wu).clean (ks := durationKeys) rfl
  have present : AnyField replacement durationKeys := TemporalDurationReject.present_iff.mp rfl
  exact ⟨_,_,⟨slot,home.patch.resolved strict,ready.method home.patch rfl,⟨_,_,made,
    TemporalInvalid.enters (ready.preserved wu) _,record.2,read,present,out⟩,(patch_exact d).1,
    (patch_exact d).2.1,TemporalDurationExactSum.fresh (slot.keep wu) out,slot.keep ext⟩,
    result,ext⟩

def Change (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (d : Duration)
    (edit : Bool) (j : ObjectId) (t : World S) :=
  if edit then Patched strict e w i d j t else j = i ∧ t = w

theorem change (strict : Bool) (home : Context e m w)
    (slot : Stored e.base w i (.duration d)) (valid : (if edit then patch d else d).valid = true) :
    ∃ j t, Change strict e w i d edit j t ∧
      Stored e.base t j (.duration (if edit then patch d else d)) ∧ w.extendsHeap t := by
  cases edit with
  | false => exact ⟨_,_,⟨rfl,rfl⟩,slot,World.unchanged _⟩
  | true => exact applyPatch strict home slot valid

end JsProof.Test262.TemporalDurationPeak
