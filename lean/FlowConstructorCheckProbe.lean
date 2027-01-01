import FlowConstructorCheckResolve

/-!
The harness probes the candidate as newTarget in Reflect.construct.
An invalid ordinary target, if it occurred, would not count as evidence
against the candidate. The two assertion spellings retain their own
harness operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

def expect (test : Bool) : Code Unit :=
  if test then .done () else .blocked "constructor assertion failed"

theorem expect_iff {test : Bool} :
    Runs sys (expect test) n () m ↔ test = true ∧ n = m := by
  cases test with
  | true => exact ⟨fun ran => by cases ran; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩

def helper (candidate : Callable) : Code Bool :=
  match reflectConstructGate .ordinary candidate with
  | .invalidNewTarget => .done false
  | .proceed => .done true
  | .invalidTarget => .blocked "invalid Reflect.construct target"

theorem helper_iff {candidate : Callable} {answer : Bool} :
    Runs sys (helper candidate) n answer m ↔ HelperReturns candidate answer ∧ n = m := by
  constructor
  · intro ran
    cases candidate with
    | ordinary => cases ran; exact ⟨.constructed rfl,rfl⟩
    | method => cases ran; exact ⟨.caught rfl,rfl⟩
  · rintro ⟨result,rfl⟩
    cases result with
    | caught bad => cases candidate with
      | ordinary => cases bad
      | method => exact .done
    | constructed eq => cases eq; exact .done

def assertion (form : Probe) (answer : Bool) : Code Unit :=
  match form with
  | .sameValue => expect (Harness.accepts (some true) (.flag answer) (.flag false))
  | .negated => expect (Harness.accepts none (.flag (!answer)) .undef)

theorem assertion_iff {answer : Bool} :
    Runs sys (assertion form answer) n () m ↔ form.asserted answer ∧ n = m := by
  cases form <;> rw [assertion,expect_iff,Harness.accepts_iff,Probe.asserted]

def probe (table : Table) (form : Probe) (p : Path) : Code Unit :=
  (select table p.names).bind fun method =>
    (helper (.method method)).bind (assertion form)

theorem probe_iff :
    Runs sys (probe table form p) n () m ↔ PassedProbe table form p ∧ n = m := by
  rw [probe,bound_step]
  constructor
  · rintro ⟨_,bound,run⟩
    obtain ⟨_,_,test,asserted⟩ := Runs.bind_iff.mp run
    obtain ⟨result,rfl⟩ := helper_iff.mp test
    obtain ⟨ok,eq⟩ := assertion_iff.mp asserted
    exact ⟨⟨_,_,bound,result,ok⟩,eq⟩
  · rintro ⟨⟨_,_,bound,result,ok⟩,rfl⟩
    exact ⟨_,bound,Runs.bind (helper_iff.mpr ⟨result,rfl⟩) (assertion_iff.mpr ⟨ok,rfl⟩)⟩

theorem probe_trace :
    Trace (probe table form p) n () m ↔ PassedProbe table form p ∧ n = m :=
  trace_iff.trans probe_iff

theorem probe_step {next : Code A} {out : A} :
    Runs sys (seq (probe table form p) next) n out m ↔
      PassedProbe table form p ∧ Runs sys next n out m := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,first,tail⟩
    obtain ⟨ok,rfl⟩ := probe_iff.mp first
    exact ⟨ok,tail⟩
  · rintro ⟨ok,tail⟩
    exact ⟨_,probe_iff.mpr ⟨ok,rfl⟩,tail⟩

end JsProof.Test262.ConstructorCheck
