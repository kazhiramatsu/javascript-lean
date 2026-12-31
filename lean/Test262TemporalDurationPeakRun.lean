import Test262TemporalDurationPeakLoop

/-!
Both loops run in sequence. Only the arithmetic scripts allocate an initial receiver, and the second loop retains this exact object.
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
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool} {src : Source} {vs : List V}

structure Program where
  mode : Mode
  high : List Row
  low : List Row
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  table p.mode false p.high && table p.mode true p.low

def Initialized (strict : Bool) (e : Env) (m : Mode) (w : World S) (i : ObjectId) (z : World S) :=
  if m.math then Empty strict e w i z ∧ Bound strict "instance" (.object i) else z = w

theorem init (strict : Bool) (home : Context e m w) :
    ∃ i z, Initialized strict e m w i z ∧ w.extendsHeap z ∧ Active e m i z := by
  by_cases h : m.math = true
  · obtain ⟨i,z,made,wz⟩ := empty strict home
    exact ⟨i,z,by rw [Initialized,ite_eq_left h]; exact ⟨made,bound _ _ _⟩,wz,
      home.keep wz,fun _ => made.slot⟩
  · exact ⟨0,w,by rw [Initialized,ite_eq_right h],World.unchanged _,home,fun bad => (h bad).elim⟩

def Executed (strict : Bool) (e : Env) (w : World S) (p : Program) (t : World S) :=
  ∃ i z u, Initialized strict e p.mode w i z ∧
    Ran strict e p.mode i false "maxCases" p.high z u ∧
    Ran strict e p.mode i true "minCases" p.low u t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {e : Env} {w : World S}, Context e p.mode w →
    ∃ t, Executed strict e w p t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S e w home
  obtain ⟨high,low⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,start,wz,active⟩ := init strict home
  obtain ⟨_,first,zu⟩ := ran strict "maxCases" active high
  obtain ⟨_,last,ut⟩ := ran strict "minCases" (active.keep zu) low
  exact ⟨_,⟨_,_,_,start,first,last⟩,World.append wz (World.append zu ut)⟩

theorem realized {p : Program} (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.mode w ∧ Executed strict e w p t := by
  obtain ⟨_,ran,_⟩ := verified ok strict (Example.context p.mode)
  exact ⟨_,_,_,Example.context _,ran⟩

end JsProof.Test262.TemporalDurationPeak
