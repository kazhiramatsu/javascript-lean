import FlowPromiseBirthSteps
import FlowLinearQueryChecks
import FlowTraceFile
import Test262PromiseBirth

/-! The source mode controls the ordinary executor's this binding.
Every assertion examines the history of the preceding constructor calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBirthComposition
open PromiseBirth
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)
open GeneratorMeta (str)

def term (t : PromiseBirth.Result) : Term → Query.Op V
  | .kind x => (term t x).bind fun v => .done (str (t.final.world.typeof v))
  | .arity x => (term t x).bind fun
    | .object id => fetch (t.final.world.data id (key "length")) .done
    | _ => .blocked "bad arity target"
  | x => fetch (x.read t) .done

theorem term_eq (t : PromiseBirth.Result) (x : Term) : eval (term t x) = x.read t := by
  induction x with
  | kind x ih => rw [term,Query.bind,ih,Term.read]; rfl
  | arity x ih =>
    rw [term,Query.bind,ih,Term.read]
    cases x.read t with
    | none => rfl
    | some v =>
      cases v with
      | object => exact Query.read _
      | _ => rfl
  | _ => exact Query.read _

def assertOne (t : PromiseBirth.Result) (c : Check) :=
  Query.compare (term t c.left) (term t c.right) fun x y => decide (Properties.same x y ≠ c.different)

theorem assert_iff (t : PromiseBirth.Result) (c : Check) :
    eval (assertOne t c) = some () ↔ c.holds t = true := by
  rw [assertOne,Query.compare_iff,term_eq,term_eq]; rfl

def inspect (p : PromiseBirth.Program) (t : PromiseBirth.Result) : Query.Op Unit :=
  insist (!p.code.isEmpty && (p.code.any (fun a => a.expected.isSome) || !p.checks.isEmpty))
    (Flow.Series.compile (assertOne t) p.checks)

theorem inspect_iff (p : PromiseBirth.Program) (t : PromiseBirth.Result) :
    eval (inspect p t) = some () ↔ p.accept t = true := by
  rw [inspect,Query.require_iff,Query.every (assert_iff t),PromiseBirth.Program.accept]
  simp only [Bool.and_eq_true]

def Trace (strict : Bool) (p : PromiseBirth.Program) (t : PromiseBirth.Result) :=
  (∃ s, Flow.VM.Trace expansion (Flow.VM.start (setup p.poisoned) ())
    (Flow.VM.start (.done s) ()) ∧ History strict s p.code t) ∧
  Flow.VM.Trace expansion (Flow.VM.start (inspect p t) ()) (Flow.VM.start (.done ()) ())

theorem trace_iff (strict : Bool) (p : PromiseBirth.Program) (t : PromiseBirth.Result) :
    Trace strict p t ↔ Success strict p t := by
  rw [Trace,Query.trace,inspect_iff]
  constructor
  · rintro ⟨⟨s,init,ran⟩,ok⟩
    rw [Query.trace,setup_eq] at init
    exact ⟨⟨s,init,(history_iff ..).mp ran⟩,ok⟩
  · rintro ⟨⟨s,init,ran⟩,ok⟩
    refine ⟨⟨s,?_,(history_iff ..).mpr ran⟩,ok⟩
    rw [Query.trace,setup_eq]; exact init

theorem Trace.post {strict : Bool} {p : PromiseBirth.Program} {t : PromiseBirth.Result}
    (tr : Trace strict p t) : PromiseBirth.Post p t := ((trace_iff ..).mp tr).post

theorem check_iff (required : Modes) (p : PromiseBirth.Program) :
    check required p = true ↔
      ∀ strict, required.includes strict = true → ∃ t, Trace strict p t := by
  rw [PromiseBirth.check_iff]
  constructor
  · intro ok b mode
    obtain ⟨t,h⟩ := ok b mode
    exact ⟨t,(trace_iff ..).mpr h⟩
  · intro ok b mode
    obtain ⟨t,h⟩ := ok b mode
    exact ⟨t,(trace_iff ..).mp h⟩

def Pass (strict : Bool) := TraceFile.Pass lexAll parse (Trace strict) strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ PromiseBirth.Pass strict effective :=
  TraceFile.transport (trace_iff strict)

theorem pass {src header body : String} {ts : Tokens} {p : PromiseBirth.Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (mode : required.includes strict = true) :
    Pass strict (script strict src) := by
  obtain ⟨t,ran⟩ := (check_iff required p).mp ok strict mode
  exact ⟨ts,p,t,lexedWith lexAll bind comment tokens strict,parsed,ran⟩

end JsProof.Test262.PromiseBirthComposition
