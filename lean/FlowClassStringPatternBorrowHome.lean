import FlowClassStringPatternWrite
import Test262StringPatternBorrow

/-! Copy the original method by ordinary Set. A later invocation
    starts lookup at the selected prototype or the wrapper itself,
    preserving the primitive or object as the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBorrow.BorrowFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked assign assign_effect assigned)
open PrimitiveHome (key)
open Values (Text Number)

def copy (i : ObjectId) (m : Method) : Code Unit :=
  (path m.paths).bind fun _ => assign i (key m.name) (.object m.owner)

theorem copy_iff {i m h t} : Flow.Runs machine (copy i m) h () t ↔ Installed h i m t := by
  rw [copy,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,found,put⟩
    obtain ⟨hit,rfl⟩ := (path_effect ..).run.mp found
    exact ⟨resolves.mp hit,assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp put)⟩
  rintro ⟨found,put⟩
  exact ⟨(),h,(path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩,
    (Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr put)⟩

def lookup (f : Frame) (m : Method) : Code Unit :=
  (Flow.OrdinaryAccess.get fire f.base (key m.name) f.receiver 3).bind fun out =>
    expectTrue (decide (out = .normal (.object m.owner)))

theorem lookup_iff {f m h t} : Flow.Runs machine (lookup f m) h () t ↔ Selected f m h t := by
  rw [lookup,Flow.Runs.bind_iff,Selected,Objects.get_iff,← Flow.OrdinaryAccess.get_iff fires]
  constructor
  · rintro ⟨out,u,read,tail⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp tail
    rw [of_decide_eq_true eq] at read
    exact read
  intro got
  exact ⟨_,_,got,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

open Values.Binary64 (significand)

def roundedBits (n : Nat) : Bool :=
  (Number.ofNat n).isFinite &&
    decide ((Number.ofNat n).finiteUnits =
      some (false,if n = 0 then 0 else significand n * 2^(n.log2+1022)))

theorem rounded_iff {n} : roundedBits n = true ↔ Rounded n := by
  rw [roundedBits,Bool.and_eq_true,decide_eq_true_eq]
  rfl

end JsProof.Test262.StringPatternBorrow.BorrowFlow
