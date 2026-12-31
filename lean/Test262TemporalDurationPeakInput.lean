import Test262TemporalDurationPeakMeasure

/-!
Construct empty durations at the actual expression sites. Copy the branded input and convert the table argument according to their order in each comparison. Only then may the default options object be allocated.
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
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool} {src : Source}

abbrev blank : Duration := {}
abbrev zero := TemporalDurationLimit.zero

structure Empty (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (t : World S) : Prop where
  target : Resolved strict w.heap e.base.root e.base.ctor (.ctor "Duration")
  callable : e.base.calls e.base.ctor = true
  convert : zero.Valid (.duration blank)
  make : Make e.base w (.duration blank) i t
  slot : Stored e.base t i (.duration blank)

theorem empty (strict : Bool) (home : Context e m w) :
    ∃ i t, Empty strict e w i t ∧ w.extendsHeap t := by
  obtain ⟨i,t,made,slot,ext⟩ := make_duration e.base w (d := blank) rfl
  exact ⟨_,_,⟨TemporalBuiltin.resolved strict (.ctor home.live.first),home.construct,
    TemporalConstruct.valid rfl,made,slot⟩,ext⟩

structure Built (e : Env) (w : World S) (src : Source) (x : V) (d : Duration)
    (j : ObjectId) (t : World S) : Prop where
  convert : Converted w src x d
  make : Make e.base w (.duration d) j t
  slot : Stored e.base t j (.duration d)

theorem build (home : Context e m w) (ready : Prepared e.base e.objectFn w src.input x)
    (arg : operand src = some d) (valid : d.valid = true) :
    ∃ j t, Built e w src x d j t ∧ w.extendsHeap t := by
  obtain ⟨j,t,made,slot,ext⟩ := make_duration e.base w valid
  exact ⟨_,_,⟨converted home.clean ready arg,made,slot⟩,ext⟩

open TemporalDurationOrder (Copy Defaults copy defaults)
open TemporalDurationRoundedSum (held)

def Two (e : Env) (w : World S) (i : ObjectId) (src : Source) (x : V)
    (d : Duration) (first : Bool) (z : World S) :=
  ∃ j t u, (if first then Built e w src x d j t ∧ Copy e.base t i blank u
      else Copy e.base w i blank t ∧ Built e t src x d j u) ∧
    Defaults u false z

theorem two (home : Context e m w) (ready : Prepared e.base e.objectFn w src.input x)
    (arg : operand src = some d) (valid : d.valid = true)
    (zeroSlot : Stored e.base w i (.duration blank)) (first : Bool) :
    ∃ z, Two e w i src x d first z ∧ w.extendsHeap z := by
  cases first with
  | true =>
    obtain ⟨j,t,left,wt⟩ := build home ready arg valid
    obtain ⟨u,right,tu⟩ := copy (held (zeroSlot.keep wt)) rfl
    obtain ⟨v,opt,uv⟩ := defaults u false
    exact ⟨_,⟨j,t,u,⟨left,right⟩,opt⟩,World.append wt (World.append tu uv)⟩
  | false =>
    obtain ⟨t,left,wt⟩ := copy (held zeroSlot) rfl
    obtain ⟨j,u,right,tu⟩ := build (home.keep wt) (ready.later wt) arg valid
    obtain ⟨v,opt,uv⟩ := defaults u false
    exact ⟨_,⟨j,t,u,⟨left,right⟩,opt⟩,World.append wt (World.append tu uv)⟩

end JsProof.Test262.TemporalDurationPeak
