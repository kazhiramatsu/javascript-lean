import FlowTemporalFieldsConvert
import FlowTemporalTextEntry
import Test262TemporalDurationReject

/-!
Decode a single heap value, using integer arithmetic on finite binary64
units. A number is accepted precisely when it is the represented value
of an exact integer literal. Missing fields remain absent. The rule
concerns the stored number. It does not reconstruct a source spelling
that was rounded before the value reached the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalFields (exactInt integer_iff)

def signed (negative : Bool) (mag : Nat) : Int :=
  if negative then -(mag : Int) else mag

def recover (n : Number) : Option Int := do
  let (negative,units) ← n.finiteUnits
  let z := signed negative (units / 2^1074)
  if exactInt z && decide (n = Number.ofInt z) then some z else none

theorem signed_exact (z : Int) : signed (decide (z < 0)) z.natAbs = z := by
  cases z with
  | ofNat => rfl
  | negSucc n => rw [signed,decide_eq_true (Int.negSucc_lt_zero n)]; rfl

theorem recover_iff {n : Number} {z : Int} :
    recover n = some z ↔ n = Number.ofInt z ∧ (TemporalConstruct.Literal.integer z).Exact := by
  constructor
  · intro ok
    rw [recover] at ok
    obtain ⟨⟨negative,units⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next yes =>
      cases rest
      rw [Bool.and_eq_true,integer_iff,decide_eq_true_eq] at yes
      exact ⟨yes.2,yes.1⟩
    next => cases rest
  · rintro ⟨rfl,ok⟩
    have units := ok
    rw [TemporalConstruct.Literal.Exact] at units
    rw [recover,units]
    dsimp only [_root_.Bind.bind, Option.bind]
    rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)),signed_exact,
      integer_iff.mpr ok, decide_eq_true rfl]
    rfl

def asScalar : V → Option (Option Scalar)
  | .primitive .undef => some none
  | .primitive (.number n) =>
    match recover n with
    | some z => some (some (.integer z))
    | none => none
  | _ => none

theorem scalar_iff : asScalar x = some v ↔ x = value v ∧ Converted v := by
  constructor
  · intro h
    cases x with
    | primitive p =>
      cases p with
      | undef => cases h; exact ⟨rfl,.missing⟩
      | number n =>
        rw [asScalar] at h
        cases got : recover n with
        | none => rw [got] at h; cases h
        | some z =>
          rw [got] at h
          cases h
          obtain ⟨rfl,valid⟩ := recover_iff.mp got
          exact ⟨rfl,.present valid⟩
      | _ => cases h
    | _ => cases h
  · rintro ⟨rfl,valid⟩
    cases valid with
    | missing => rfl
    | present ok =>
      rw [value,Scalar.value,asScalar,recover_iff.mpr ⟨rfl,ok⟩]

def inspect (j : ObjectId) (k : Part) : Code S (Option Scalar) :=
  (TemporalWorld.lookup 3 j k.key).bind fun x => pick (asScalar x)

theorem inspect_iff : Runs sys (inspect j k) w v t ↔
    ReadAt w j k v ∧ Converted v ∧ w = t := by
  rw [inspect,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,done⟩
    obtain ⟨read,rfl⟩ := TemporalWorld.lookup_iff.mp got
    obtain ⟨converted,rfl⟩ := pick_iff.mp done
    obtain ⟨rfl,ok⟩ := scalar_iff.mp converted
    exact ⟨read,ok,rfl⟩
  · rintro ⟨read,ok,rfl⟩
    exact ⟨_,_,TemporalWorld.lookup_iff.mpr ⟨read,rfl⟩,
      pick_iff.mpr ⟨scalar_iff.mpr ⟨rfl,ok⟩,rfl⟩⟩

end JsProof.Test262.TemporalDurationRejectComposition
