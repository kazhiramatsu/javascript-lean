import Test262TemporalCalendarSumConvert

/-!
Prove a positive ISO duration conversion and exact result slots. The rejected string must start with a decimal digit, excluding both the duration designator and a leading sign.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (sum Sum)
open TemporalDurationExcess (action signs adjust Env Context)
open TemporalInvalid (Realm MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalCalendarSum (Converted stringInput)
open TemporalDurationExactSum (Record fields actual usable From create fresh)
open TemporalTypes (Part)
open TemporalBuiltin (Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {s bad : Text} {xs : List Literal}

def missing : Text → Bool
  | [] => false
  | c::cs => decide (48 ≤ c ∧ c ≤ 57 ∧ DurationLiteral.sign (c::cs) = none)

structure BadPrefix (text : Text) : Prop where
  digit : ∃ c cs, text = c::cs ∧ 48 ≤ c ∧ c ≤ 57
  noSign : DurationLiteral.sign text = none
  invalid : ∀ d, ¬DurationLiteral.Parsed text d
  fails : DurationLiteral.parse text = none

theorem badPrefix (ok : missing bad = true) : BadPrefix bad := by
  cases bad with
  | nil => cases ok
  | cons c cs =>
    rw [missing,decide_eq_true_eq] at ok
    refine ⟨⟨_,_,rfl,ok.1,ok.2.1⟩,ok.2.2,?_,?_⟩
    · rintro _ ⟨_,_,hit,_⟩
      rw [ok.2.2] at hit
      cases hit
    · rw [DurationLiteral.parse,ok.2.2]
      rfl

def accepted (a : Duration) (sub : Bool) (s : Text) (xs : List Literal) :=
  (DurationLiteral.parse s).any fun b =>
    decide (save b = some b) && signs sub b && (sum a sub b).any fun d =>
      decide (save d = some d) && TemporalHelpers.check (.duration d) .duration xs

structure Result (a : Duration) (sub : Bool) (s : Text) (xs : List Literal)
    (b d : Duration) : Prop where
  parse : DurationLiteral.parse s = some b
  valid : save b = some b
  signed : signs sub b = true
  exact : Sum a sub b d
  captured : Saved d d
  helper : TemporalHelpers.Matches (.duration d) .duration xs

theorem checked (ok : accepted a sub s xs = true) : ∃ b d, Result a sub s xs b d := by
  cases read : DurationLiteral.parse s with
  | none => rw [accepted,read] at ok; cases ok
  | some b =>
    rw [accepted,read,Option.any_some,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨arg,sign⟩,ok⟩ := ok
    cases made : sum a sub b with
    | none => rw [made] at ok; cases ok
    | some d =>
      rw [made,Option.any_some,Bool.and_eq_true] at ok
      exact ⟨_,_,read,of_decide_eq_true arg,sign,DurationTime.summed made,
        Resolution.saved (of_decide_eq_true ok.1),TemporalHelpers.matches_check ok.2⟩

end JsProof.Test262.TemporalStringSum
