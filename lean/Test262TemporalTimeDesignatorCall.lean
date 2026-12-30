import Test262TemporalTimeDesignatorSyntax

/-!
Methods, wrapped time properties and comparisons use the same entry
rules, including operand conversion order. Only a represented parse
error may yield an observed RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)

variable {S : Type} {w t u : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i : ObjectId} {x : Text} {a : Action}
  {p : Program} {helpers strict : Bool}

inductive Answer (s : Site) (b : Option Fixture) (a : Attempt)
    (q : Time) (v : ISO.Result) : Prop where
  | exactDistance {p d} : a = .receiver → (s.op = .since ∨ s.op = .until) →
      TemporalRecord.other b .bound = some p →
      Exact.Result (decide (s.op = .since)) .hour p (.time q) d →
      v = .value ⟨.duration d,.utc⟩ → Answer s b a q v
  | sign {first o} : a = .compare first o →
      compare b o first q = some v → Answer s b a q v
  | common : TemporalLeap.invoke s b a (reading q) = some v → Answer s b a q v

theorem answer {arg q v} (hit : invoke s b arg q = some v) : Answer s b arg q v := by
  cases arg with
  | direct | plainTimeBag | offset => exact .common hit
  | compare first o => exact .sign rfl hit
  | receiver =>
    by_cases h : s.op = .since ∨ s.op = .until
    · simp only [invoke,h,ite_true] at hit
      unfold distance at hit
      cases hb : TemporalRecord.other b .bound with
      | none => rw [hb] at hit; cases hit
      | some p =>
        rw [hb] at hit
        cases hc : Exact.compute (decide (s.op = .since)) .hour p (.time q) with
        | none => simp only [bind,Option.bind,hc] at hit; cases hit
        | some d =>
          simp only [bind,Option.bind,hc] at hit
          cases hit
          exact .exactDistance rfl h hb (Exact.computed hc) rfl
    · simp only [invoke,h,ite_false] at hit
      exact .common hit

inductive Finish (r : Realm) (s : Site) (b : Option Fixture) (x : Text)
    (a : Action) (w t : World S) : Prop where
  | rejected {why} : classify x = some (.bad why) → Derivation x (.bad why) →
      a.goal = .raises → TemporalInvalid.Caught r w t → Finish r s b x a w t
  | accepted {q v y} : classify x = some (.ok q) → Derivation x (.ok q) →
      Copies r w (reading q) b a.arg y → Answer s b a.arg q v → v.valid = true →
      Returned r y v t → observed v a.goal = true → Finish r s b x a w t

theorem observed_fields {fn xs v}
    (ok : observed (.value v) (.check (.helper fn xs)) = true) :
    TemporalHelpers.Matches v.payload fn xs := TemporalHelpers.matches_check ok

structure Call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i : ObjectId) (x : Text) (a : Action) (w t : World S) : Prop where
  listed : s.target.Listed
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  called : r.calls r.fn = true
  result : ∃ u, Entered r s b w i (text x) false a.arg u ∧ Finish r s b x a u t

theorem supported (h : enabled s = true) : s.target.Listed := by
  apply TemporalBuiltin.listed
  cases s with
  | mk f op =>
    cases f <;> cases op <;> first | rfl | cases h

theorem call (strict : Bool) (live : Live r s w) (permit : enabled s = true)
    (peer : Bound r w s b i) (ok : test s b x a = true) :
    ∃ t, Call strict r s b i x a w t ∧ w.extendsHeap t := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨u,go,wu⟩ := TemporalLeap.enter_arguments (x := a.step) (text x) live peer ok.1.1 ok.1.2
  obtain ⟨v,hit,obs⟩ := TemporalTransfer.some_hit ok.2
  have done_ : ∃ t, Finish r s b x a u t ∧ u.extendsHeap t := by
    cases v with
    | bad c =>
      have why : a.goal = .raises := by
        simp only [matchGoal] at obs
        cases e : a.goal <;> rw [e] at obs <;> first | rfl | cases obs
      obtain ⟨t,caught,ext⟩ := TemporalInvalid.caught (live.preserved wu)
      exact ⟨_,.rejected hit (classified hit) why caught,ext⟩
    | ok q =>
      obtain ⟨v,result,checks⟩ := TemporalTransfer.some_hit obs
      obtain ⟨valid,expected⟩ := Bool.and_eq_true_iff.mp checks
      have good : (reading q).payload.valid = true := TimeDesignator.valid hit
      obtain ⟨y,copies,uy⟩ := TemporalLeap.copies go good
      obtain ⟨t,returned,yt⟩ := TemporalText.returned r y valid
      exact ⟨_,.accepted hit (classified hit) copies (answer result) valid returned expected,
        World.append uy yt⟩
  obtain ⟨t,out,ut⟩ := done_
  exact ⟨_,⟨supported permit,live.resolved strict,live.callable,u,go,out⟩,World.append wu ut⟩

end JsProof.Test262.TemporalTimeDesignator
