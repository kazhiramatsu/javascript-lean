import FlowClassPrivateEvalField
import FlowClassPrivateEvalNegative
import Test262ClassPrivateEvalFacts
import FlowRun

/-! A common trace for the outer script and the separately parsed eval
    source. The method route agrees with a public call on the fresh-class
    machine once eval declaration instantiation has succeeded. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

def Evaluates {α : Type} (op : FreshFlow.Task α) (s : Fresh.World) (a : α)
    (t : Fresh.World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start op s) (Flow.VM.start (.done a) t)

def compile : Program → FreshFlow.Task (List PrivateEval.Event)
  | .early e => early e
  | .field f => field f
  | .method m => method m

def Execution (p : Program) (out : List PrivateEval.Event) (t : Fresh.World) : Prop :=
  Evaluates (compile p) {} out t

variable {m : PrivateEval.Method} {p : Program} {s t u : Fresh.World}
  {out other : List PrivateEval.Event}

theorem routed {pair key f id args result}
    (selected : m.Selected pair s key f)
    (entered : (m.activation f id args).enabled) :
    Evaluates (run (m.activation f id args)) s result t ↔
      Evaluates (call f id (arguments m.params args)) s result t := by
  obtain ⟨_,_,_,installed,_⟩ := selected
  have shape : f.item.body = .access (m.code.access m.returns) := by rw [installed]; rfl
  rw [Evaluates,Evaluates,Flow.VM.execution_iff,Flow.VM.execution_iff,run_iff,call_access shape]
  exact ⟨fun ok => ok.2.2,fun ok => ⟨entered,(Code.entered entered.1).1,ok⟩⟩

theorem cut :
    Execution (.method m) out t ↔
      ∃ p next id cause, Evaluates (classes m) {} p p.state ∧
        Evaluates (positive m p) p.state () next ∧
        Evaluates (receiver m.other.isStatic p.second) next id t ∧
        Evaluates (negative m p id) t cause t ∧ out = [.same m.expect m.expect,.caught cause] := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,compile,method,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,made,rest⟩
    cases (classes_iff.mp made).2
    obtain ⟨⟨⟩,_,ok,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,called,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,neg,last⟩ := Runs.bind_iff.mp rest
    cases last
    cases (negative_iff.mp neg).2
    exact ⟨p,_,_,_,Flow.VM.execution_iff.mpr made,Flow.VM.execution_iff.mpr ok,
      Flow.VM.execution_iff.mpr called,Flow.VM.execution_iff.mpr neg,rfl⟩
  · rintro ⟨_,_,_,_,made,ok,called,neg,rfl⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp made,Runs.bind_iff.mpr ⟨(),_,
      Flow.VM.execution_iff.mp ok,Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp called,
        Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp neg,.done⟩⟩⟩⟩

theorem execution_iff : (∃ t, Execution p out t) ↔ p.Passed out := by
  constructor
  · rintro ⟨_,ran⟩
    have did := Flow.VM.execution_iff.mp ran
    cases p with
    | early => exact (early_iff.mp did).1
    | field => exact field_iff.mp ⟨_,did⟩
    | method => exact method_iff.mp ⟨_,did⟩
  · intro ok
    cases p with
    | early => exact ⟨_,Flow.VM.execution_iff.mpr (early_iff.mpr ⟨ok,rfl⟩)⟩
    | field =>
      obtain ⟨_,ran⟩ := field_iff.mpr ok
      exact ⟨_,Flow.VM.execution_iff.mpr ran⟩
    | method =>
      obtain ⟨_,ran⟩ := method_iff.mpr ok
      exact ⟨_,Flow.VM.execution_iff.mpr ran⟩

theorem unique (first : Execution p out t) (second : Execution p other u) : out = other ∧ t = u :=
  (Flow.VM.execution_iff.mp first).deterministic (Flow.VM.execution_iff.mp second)

theorem cause (ran : Execution (.method m) out t) :
    out = [.same m.expect m.expect,
      .caught (if m.called = m.name then .brand else .undefinedCall)] :=
  PrivateEval.Method.Passed.cause (execution_iff.mp ⟨_,ran⟩)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p events t, LexedWith PrivateEval.lexAll strict effective ts ∧ Read.raw ts = some p ∧
    Read.inner p.marker p.params p.code.text = some p.code ∧ Execution p events t

theorem pass_iff {strict effective} : Pass strict effective ↔ PrivateEval.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,_,lex,outer,inner,ran⟩
    exact ⟨_,_,_,lex,outer,inner,execution_iff.mp ⟨_,ran⟩⟩
  · rintro ⟨_,_,_,lex,outer,inner,ok⟩
    obtain ⟨_,ran⟩ := execution_iff.mpr ok
    exact ⟨_,_,_,_,lex,outer,inner,ran⟩

end JsProof.Test262.Classes.PrivateEval.DirectFlow
