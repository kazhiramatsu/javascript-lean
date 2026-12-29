import Test262TemporalDurationStringCall

/-!
Resolve the requested operation, read the same receiver that the
constructor initialized, and allocate a fresh result. A duration value
built from a string is distinct from that result in arithmetic calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

theorem invoke (ambient : Ambient r s w) (locals : Locals r w e) (method : q.op = s.op)
    (parsed : DurationLiteral.Parsed a.value d) (valid : d.valid = true)
    (ok : eval e s d q = some out) :
    ∃ v t, Invocation r s e a d w q out v t ∧ Output r s t out v ∧ w.extendsHeap t := by
  cases q with
  | fromString =>
    rw [eval] at ok
    split at ok
    · next same =>
      cases ok
      obtain ⟨j,t,made,seen,ext⟩ := make_duration r w valid
      exact ⟨_,_,.fromString same (.string rfl parsed made),.object seen same.symm,ext⟩
    · cases ok
  | compare name first =>
    rw [eval] at ok
    cases found : lookup e name with
    | none => rw [found] at ok; cases ok
    | some payload =>
      rw [found] at ok
      cases payload <;> try cases ok
      case duration other =>
        change (do guard (s.family = .duration ∧ other = d)
                   pure Result.zero) = some out at ok
        simp only [guard] at ok
        split at ok
        · next same =>
          cases ok
          rw [same.2] at found
          obtain ⟨i,seen⟩ := locals _ _ found
          obtain ⟨t,both,ext⟩ := compared first seen parsed
          exact ⟨_,_,.compare same.1 found seen both,.zero,ext⟩
        · cases ok
  | arithmetic name sub =>
    rw [eval] at ok
    cases found : lookup e name with
    | none => rw [found] at ok; cases ok
    | some v =>
      rw [found] at ok
      change (do guard (s.family = v.family)
                 pure (Result.object (← DurationTime.shift v sub d))) = some out at ok
      simp only [guard] at ok
      split at ok
      · next family =>
        cases h : DurationTime.shift v sub d with
        | none => rw [h] at ok; cases ok
        | some y =>
          rw [h] at ok
          cases ok
          have shift := DurationTime.shifted h
          obtain ⟨i,receiver⟩ := locals _ _ found
          have ready : Ready r w s.family i := family.symm ▸ receiver.ready
          have member : s.op.proto = true := by rw [← method]; cases sub <;> rfl
          obtain ⟨j,u,converted,_,wu⟩ := make_duration r w valid
          obtain ⟨k,t,made,seen,ut⟩ := allocate r u shift.valid
          exact ⟨_,_,.arithmetic found receiver (ready.method ambient.live member)
            (TemporalInvalid.enters ready _) (.string rfl parsed converted) shift made,
            .object seen (shift.family.trans family.symm),World.append wu ut⟩
      · cases ok

end JsProof.Test262.TemporalDurationString
