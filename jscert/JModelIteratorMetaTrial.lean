import JModelGeneratorProbe
import FlowClassLinearClosed
import FlowConstructorCheckNew

/-!
A reflective helper test is followed by target resolution, argument evaluation, a callability gate and a TypeError handler. The local counter gives a separate check of the allocation count. A failed lookup cannot pass as a constructor rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReflection
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open Flow.Linear (isolate closed)
open Constructors (HelperReturns EvaluateNew)
abbrev Method := Test262.Properties.Method

def trial (m : Method) (a : Constructors.Attempt) (expected : Bool)
    (now : Values.Number) : ConstructorCheck.Code Unit :=
  (ConstructorCheck.helper (.method m)).bind fun b =>
    ConstructorCheck.seq (ConstructorCheck.expect (decide (b = expected)))
      (ConstructorCheck.attempt [m] now a)

variable {m : Method} {a : Constructors.Attempt} {expected : Bool}
  {now : Values.Number} {n k : Nat} {s t : World}

theorem trial_iff :
    ConstructorCheck.Trace (trial m a expected now) n () k ↔
      HelperReturns (.method m) expected ∧ EvaluateNew [m] now a n .typeError k := by
  rw [ConstructorCheck.trace_iff,trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨b,_,head,tail⟩
    obtain ⟨h,rfl⟩ := ConstructorCheck.helper_iff.mp head
    obtain ⟨_,check,last⟩ := ConstructorCheck.seq_iff.mp tail
    obtain ⟨eq,rfl⟩ := ConstructorCheck.expect_iff.mp check
    cases of_decide_eq_true eq
    exact ⟨h,ConstructorCheck.attempt_iff.mp last⟩
  · rintro ⟨h,new⟩
    exact ⟨expected,n,ConstructorCheck.helper_iff.mpr ⟨h,rfl⟩,
      ConstructorCheck.seq_iff.mpr ⟨n,ConstructorCheck.expect_iff.mpr
        ⟨decide_eq_true rfl,rfl⟩,ConstructorCheck.attempt_iff.mpr new⟩⟩

def reject (m : Method) (a : Constructors.Attempt) (expected : Bool)
    (now : Values.Number) (n : Nat) : Code World Unit :=
  (isolate n (closed (trial m a expected now))).bind fun r =>
    insist (decide (r.2 = n)) (.done ())

theorem reject_iff : Ends (reject m a expected now n) s () t ↔
    HelperReturns (.method m) expected ∧ EvaluateNew [m] now a n .typeError n ∧ t = s := by
  rw [reject,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟨⟩,k⟩,_,run,res⟩
    obtain ⟨trace,rfl⟩ := Flow.Linear.isolate_trace.mp run
    obtain ⟨eq,done⟩ := checked.mp res
    have same : k = n := of_decide_eq_true eq
    cases same
    cases relation.mp done
    obtain ⟨probe,new⟩ := trial_iff.mp (Flow.Linear.closed_trace.mp trace)
    exact ⟨probe,new,rfl⟩
  · rintro ⟨probe,new,rfl⟩
    exact ⟨((),n),_,Flow.Linear.isolate_trace.mpr
      ⟨Flow.Linear.closed_trace.mpr (trial_iff.mpr ⟨probe,new⟩),rfl⟩,
      checked.mpr ⟨decide_eq_true rfl,relation.mpr .done⟩⟩

def probe (i : ObjectId) (k : Key) (q : Probe) : Code World Unit :=
  (GeneratorMetaComposition.probe i k q).bind fun _ => .done ()

theorem probe_iff {i : ObjectId} {key : Key} {q : Probe} :
    Ends (probe i key q) s () t ↔ ∃ d, q.run s i key = some (d,t) := by
  rw [probe,AsyncMachine.bind]
  constructor
  · rintro ⟨d,_,run,done⟩
    cases relation.mp done
    exact ⟨d,GeneratorMetaComposition.probe_iff.mp (relation.mp run)⟩
  · rintro ⟨d,run⟩
    exact ⟨d,t,relation.mpr (GeneratorMetaComposition.probe_iff.mpr run),relation.mpr .done⟩

theorem probed {i : ObjectId} {key : Key} {q : Probe} :
    Ends (probe i key q) s () t ↔ (do
      let (_,u) ← q.run s i key
      return u) = some t := by
  rw [probe_iff]
  constructor
  · rintro ⟨_,ran⟩
    exact GeneratorMeta.repack ran rfl
  · intro ok
    obtain ⟨⟨_,_⟩,ran,last⟩ := GeneratorMeta.unpack ok
    cases last
    exact ⟨_,ran⟩

end JsProof.JSCert.Registered.IteratorReflection
