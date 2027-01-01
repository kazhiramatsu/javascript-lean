import FlowClassBindingsAppend
import FlowClassBindingsHeritage
import FlowClassBindingsLog
import Test262ClassBindingsStability
import FlowRun

/-! The temporal-dead-zone and full-class paths both start in an empty
    environment. Every successful full run has a witness for each boundary
    state in the classBindings report. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def compile : Program → Task (List Observation)
  | .early p =>
    (early p).bind fun
    | .referenceError => .done [.referenceError]
    | _ => .blocked "expected an early name read to fail"
  | .definition d =>
    (prepare d).bind fun _ =>
    (elements d d.members).bind fun completion =>
    (complete d completion).bind fun _ => log d.after

def Execution (p : Program) (out : List Observation) (t : State) : Prop :=
  Evaluates (compile p) {} out t ∧ rows out

variable {p : Program} {d : Definition} {out other : List Observation} {t u : State}

theorem early_run {p : EarlyRead} :
    Execution (.early p) out t ↔ p.result = some .referenceError ∧
      p.parent = p.name ∧ t = p.outer.fresh (some p.name) ∧ out = [.referenceError] := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨a,_,got,last⟩,_⟩
    obtain ⟨error,rfl⟩ := early_iff.mp got
    cases a <;> cases last
    exact ⟨error,ClassBindings.early_iff.mp error,rfl,rfl⟩
  · rintro ⟨error,_,rfl,rfl⟩
    exact ⟨⟨_,_,early_iff.mpr ⟨error,rfl⟩,.done⟩,trivial,trivial⟩

theorem definition_iff :
    Execution (.definition d) out t ↔
      ∃ r, Executed d r ∧ NameRead d.form ∧ t = r.result.final ∧ out = r.result.events := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,ready,first,rest⟩,diagonal⟩
    obtain ⟨stop,_,ran,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨seq,rfl⟩ := elements_iff.mp ran
    obtain ⟨⟨⟩,exposed,finish,observed⟩ := Runs.bind_iff.mp tail
    exact ⟨⟨ready,stop,exposed,⟨t,out⟩⟩,⟨prepared_iff.mp first,seq,complete_iff.mp finish,
      log_iff.mp ⟨observed,diagonal⟩⟩,name_read _,rfl,rfl⟩
  · rintro ⟨r,run,_,rfl,rfl⟩
    obtain ⟨after,diagonal⟩ := log_iff.mpr run.observed
    exact ⟨⟨(),_,prepared_iff.mpr run.initialized,Runs.bind_iff.mpr
      ⟨_,_,elements_iff.mpr ⟨run.evaluated,rfl⟩,Runs.bind_iff.mpr
        ⟨(),_,complete_iff.mpr run.completed,after⟩⟩⟩,diagonal⟩

theorem execution_iff : (∃ t, Execution p out t) ↔ Evaluated p out := by
  constructor
  · rintro ⟨t,run⟩
    cases p with
    | early =>
      obtain ⟨bad,name,_,rfl⟩ := early_run.mp run
      exact .early bad name
    | definition =>
      obtain ⟨_,ok,name,_,rfl⟩ := definition_iff.mp run
      exact .definition ok name
  · intro ok
    cases ok with
    | early bad name => exact ⟨_,early_run.mpr ⟨bad,name,rfl,rfl⟩⟩
    | definition ok name => exact ⟨_,definition_iff.mpr ⟨_,ok,name,rfl,rfl⟩⟩

theorem unique (one : Execution p out t) (two : Execution p other u) : out = other ∧ t = u :=
  (Flow.VM.execution_iff.mp one.1).deterministic (Flow.VM.execution_iff.mp two.1)

theorem retained {x} (ran : Execution (.definition d) out t)
    (named : d.form.inner = some x) (v : Datum) :
    Evaluates (invoke ⟨.inside,.read x⟩) t (.value .constructor) t ∧
    Evaluates (invoke ⟨.inside,.write x v⟩) t .typeError t := by
  obtain ⟨_,trace,_,rfl,_⟩ := definition_iff.mp ran
  obtain ⟨read,write⟩ := trace.retained named v
  exact ⟨call_iff.mpr read,call_iff.mpr write⟩

end JsProof.Test262.ClassBindings.BindingFlow
