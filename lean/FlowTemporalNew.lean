import FlowConstructorCheckNew
import Test262TemporalNew

/-!
Temporal permits both assertion orders. Each assertion resolves its
own intrinsic table. The setup and argument trace of the rejected
new expression is preserved even when the probe runs last.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNewComposition
open Constructors TemporalNew ConstructorCheck
open Values (Number)
open Flow (Runs)
variable {A : Type} {sys : Flow.System Nat Empty Unit}
  {n m : Nat} {now : Number} {p : TemporalNew.Program} {strict : Bool}

def test (p : TemporalNew.Program) : Code Unit :=
  probe (methods p.probe) .sameValue p.probe

def call (p : TemporalNew.Program) (now : Number) : Code Unit :=
  attempt (methods p.invocation.target) now p.invocation

def compile (p : TemporalNew.Program) (now : Number) : Code Unit :=
  if p.probeFirst then seq (test p) (call p now) else seq (call p now) (test p)

theorem compile_iff : Runs sys (compile p now) n () m ↔
    Probed p ∧ EvaluateNew (methods p.invocation.target) now p.invocation n .typeError m := by
  rw [compile]
  cases order : p.probeFirst with
  | true =>
    rw [ite_eq_left rfl,test,probe_step,call,attempt_iff]
    rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,seq_iff]
    constructor
    · rintro ⟨_,ran,checked⟩
      obtain ⟨ok,rfl⟩ := ConstructorCheck.probe_iff.mp checked
      exact ⟨ok,attempt_iff.mp ran⟩
    · rintro ⟨ok,run⟩
      exact ⟨_,attempt_iff.mpr run,ConstructorCheck.probe_iff.mpr ⟨ok,rfl⟩⟩

theorem trace :
    Trace (compile p now) n () m ↔
      Probed p ∧ EvaluateNew (methods p.invocation.target) now p.invocation n .typeError m :=
  trace_iff.trans compile_iff

def File (p : TemporalNew.Program) : Prop :=
  ∀ now start, Trace (compile p now) start () (evaluate start p.invocation.arguments).2

theorem file_iff : File p ↔ Completed p := by
  constructor
  · intro ok
    have checked : Probed p := (trace.mp (ok .posZero 0)).1
    have tried : Tried p := fun now start => (trace.mp (ok now start)).2
    cases order : p.probeFirst with
    | true => exact .probeThenNew order checked tried
    | false => exact .newThenProbe order tried checked
  · intro ok now start
    cases ok with
    | probeThenNew _ checked tried | newThenProbe _ tried checked =>
      exact trace.mpr ⟨checked,tried now start⟩

theorem check_iff : TemporalNew.check p = true ↔ File p := by
  refine ⟨fun ok => file_iff.mpr (TemporalNew.verified ok),?_⟩
  intro ok
  obtain ⟨checked,tried⟩ := trace.mp (ok .posZero 0)
  exact (Bool.and_eq_true _ _).mpr ⟨(Constructors.probe_iff _ _ _).mpr checked,tried.checked⟩

theorem execution_iff : Trace (compile p now) n () m ↔
    File p ∧ m = n + allocationCount p.invocation.arguments := by
  constructor
  · intro ran
    obtain ⟨checked,tried⟩ := trace.mp ran
    have accepted : TemporalNew.check p = true :=
      (Bool.and_eq_true _ _).mpr ⟨(Constructors.probe_iff _ _ _).mpr checked,tried.checked⟩
    cases tried with
    | rejects _ _ args _ => exact ⟨check_iff.mp accepted,allocations args⟩
  · rintro ⟨ok,eq⟩
    have completed := ok now n
    rw [allocations (evaluate_steps _ _),← eq] at completed
    exact completed

theorem append_iff {next : Code A} {out : A} :
    Trace (seq (compile p now) next) n out m ↔
      File p ∧ Trace next (n + allocationCount p.invocation.arguments) out m := by
  rw [seq,bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,tail⟩
    obtain ⟨ok,rfl⟩ := execution_iff.mp first
    exact ⟨ok,tail⟩
  · rintro ⟨ok,tail⟩
    exact ⟨_,_,execution_iff.mpr ⟨ok,rfl⟩,tail⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Arrow.Lexed strict effective ts ∧ TemporalNew.parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalNew.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Arrow.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : TemporalNew.parse ts = some p)
    (ok : TemporalNew.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,Arrow.lexed bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TemporalNewComposition
