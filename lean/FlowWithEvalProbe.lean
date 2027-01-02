import FlowWithEvalUpdate

/-!
Post-eval probes start outside the with record. Each resolves the
global name afresh. Reading a deleted field and dereferencing its
undefined value therefore have different outcomes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open Objects.Compound
open WithEnvironment (Action)
open GeneratorMeta (V key num str flag)
open WithEval (globalScope environment)
open WithEval (Store Atom Item Update Access Probe Check Recovery scope)
variable {h t u : Store} {v : V} {op : Update} {p : WithEval.Program}

abbrev ProbePlan := Action WithEval.Code V

def get (id : Nat) (k : Objects.Key) : ProbePlan :=
  WithEnvironment.get (scope "p1").calls id k

theorem get_eq (id k h) : effect (get id k) h = WithEval.get h id k :=
  WithEnvironment.get_eq ..

def call (id : Nat) : ProbePlan := .read fun h =>
  fetch (WithEval.codeAt id h.extra) fun n =>
    (ReturnFlowComposition.invoke .undef (.done (.returned (num n)))).bind fun
      | .ok v => .done (.normal v)
      | .error _ => .blocked "constant body threw"

theorem call_eq (id h) : effect (call id) h = WithEval.call id h := by
  rw [call,effect,WithEval.call]
  cases WithEval.codeAt id h.extra <;> rfl

def inspect (a : Access) : V → ProbePlan
  | .primitive .undef | .primitive .null => .done .typeError
  | .object id =>
    match a with
    | .field name => get id (key name)
    | .element => get id (Objects.Assign.indexKey 2)
    | .invoke => call id
  | _ => .blocked "unsupported primitive"

theorem inspect_eq (a x h) : effect (inspect a x) h = WithEval.inspect a x h := by
  cases x with
  | object id =>
    cases a with
    | field | element => exact get_eq ..
    | invoke => exact call_eq ..
  | primitive d => cases d <;> rfl
  | _ => rfl

def evaluate : Probe → ProbePlan
  | .binding => (load (scope "x") [globalScope] globalScope).bind fun x => .done (.normal x)
  | .deleted => enter.bind fun _ => get 1 (key "del")
  | .direct => enter.bind fun _ => get 1 (key "p1")
  | .nested a => enter.bind fun _ =>
      (get 1 (key "p1")).bind fun
      | .normal x => inspect a x
      | _ => .blocked "unable to read outer property"

theorem evaluate_eq (p h) : effect (evaluate p) h = WithEval.evaluate p h := by
  cases p with
  | binding => rw [evaluate,sequence,load_eq,WithEval.evaluate];rfl
  | direct | deleted =>
    rw [evaluate,resume,enter_eq,WithEval.evaluate]
    apply continue_eq; intro s
    exact get_eq ..
  | nested a =>
    rw [evaluate,resume,enter_eq,WithEval.evaluate]
    apply continue_eq;intro s
    rw [sequence,get_eq]
    apply continue_eq;rintro ⟨out,t⟩
    cases out with
    | normal x => exact inspect_eq ..
    | _ => rfl

theorem removed (outer old caught a) : ∃ t,
    Trace (update .remove) (WithEval.initial outer old true caught) (flag true) t ∧
    Trace (evaluate .direct) t (.normal .undef) t ∧
    Trace (evaluate .deleted) t (.normal (flag true)) t ∧
    Trace (evaluate (.nested a)) t .typeError t := by
  obtain ⟨t,run,direct,del,nested⟩ := WithEval.missing_errors outer old caught a
  exact ⟨t,trace_iff.mpr ((update_eq ..).trans run),trace_iff.mpr ((evaluate_eq ..).trans direct),
    trace_iff.mpr ((evaluate_eq ..).trans del),trace_iff.mpr ((evaluate_eq ..).trans nested)⟩

end JsProof.Test262.WithEvalComposition
