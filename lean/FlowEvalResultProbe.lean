import FlowEvalResultCode
import Test262EvalResultProbe

/-!
The expected expression runs in the poststate of the actual
evaluation. Catch tests consume only throws. Direct comparison uses
strict equality and indirect comparison uses SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


open EvalResult (Atom Probe Observation asText)
variable {p : Probe} {o : Observation}

def atom : Atom → Code State V
  | .read x => read x
  | .number n => .done (num n)
  | .text x => .done (.primitive (.text x))
  | .boolean b => .done (.primitive (.flag b))
  | .null => .done (.primitive .null)
  | .undef => .done .undef

theorem atom_eq (a : Atom) (s : State) :
    effect (atom a) s = (a.eval s).map fun v => (v,s) := by
  cases a with
  | read x => exact read_eq x s
  | _ => rfl

def compare (p : Probe) (arg actual : V) : Code State Observation :=
  (atom p.expected).bind fun expected =>
    insist (p.kind.agrees actual expected) (.done ⟨p.kind,arg,actual,expected⟩)

def probe (strings caller : Bool) (p : Probe) : Code State Observation :=
  (atom p.argument).bind fun arg =>
    (invoke strings (p.site caller) arg).bind fun result =>
      fetch (EvalResult.extract p.kind result) (compare p arg)

theorem probe_eq (strings caller : Bool) (p : Probe) (s : State) :
    effect (probe strings caller p) s = EvalResult.probe strings caller p s := by
  rw [probe,sequence,atom_eq,EvalResult.probe]
  cases p.argument.eval s with
  | none => rfl
  | some arg =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    rw [sequence,invoke_eq]
    cases EvalResult.perform EvalResult.engine strings (p.site caller) arg s with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      dsimp only [Option.bind,Bind.bind]
      rw [Flow.Linear.lookup]
      cases EvalResult.extract p.kind c with
      | none => rfl
      | some actual =>
        dsimp only [Option.bind,Bind.bind]
        rw [compare,sequence,atom_eq]
        cases p.expected.eval t with
        | none => rfl
        | some expected =>
          dsimp only [Option.map,Bind.bind,Option.bind]
          cases p.kind.agrees actual expected <;> rfl

theorem probe_iff :
    Trace (probe strings caller p) s o t ↔ EvalResult.Probed strings caller p s o t := by
  rw [Trace,trace_iff,probe_eq,EvalResult.probe_iff]

theorem identity (ran : Trace (probe strings caller p) s o t)
    (skip : asText o.argument = none) : o.actual = o.argument ∧ t = s :=
  (probe_iff.mp ran).identity skip

theorem indirect (ran : Trace (probe strings caller p) s o t)
    (route : p.kind.direct = false) : o.actual = o.expected :=
  (probe_iff.mp ran).indirect route

theorem nested {text : Text} (ran : Trace (probe strings caller p) s o t)
    (str : asText o.argument = some text) :
    strings = true ∧ ∃ stmt result, AnnexConflict.Decoded EvalResult.Inner.read [text] stmt ∧
      Trace (body p.kind.direct (p.site caller).strictCaller stmt) s result t ∧
      EvalResult.transfer result = p.kind.reply o.actual := by
  obtain ⟨yes,stmt,result,parsed,step,final⟩ := (probe_iff.mp ran).nested str
  exact ⟨yes,stmt,result,parsed,trace_iff.mpr ((modeled ..).trans step),final⟩

end JsProof.Test262.EvalResultComposition
