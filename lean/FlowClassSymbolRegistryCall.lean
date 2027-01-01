import FlowClassSymbolRegistryHook

/-! Fresh symbols and interned symbols append different journal entries.
    keyFor rejects a wrapper without dispatching any conversion hook. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def record (o : Observation) (v : V) : Code Result :=
  .read fun s => .write (s.record o) (.done (.ok v))

def issue (e : Event) : Code Result :=
  .read fun s =>
  let token := Token.allocated (e.cell s.history.length)
  .write {s with history := e :: s.history} (.done (.ok (.token token)))

theorem issued (e s) : effect (issue e) s = some (allocate s e) := rfl

def submit (r : Origin) (m : Option Method) (v : V) : Code Result :=
  (text r v).bind fun
  | .error why => .done (.error why)
  | .ok input => issue (if m.isSome then .intern input else .create (some input))

theorem submitted (r m v s) :
    effect (submit r m v) s = (do
      match ← stringify r v with
      | .error e => return (.error e,s)
      | .ok t => return allocate s (if m.isSome then .intern t else .create (some t))) := by
  rw [submit]
  apply (text_read r v s).then_do
  intro answer
  cases answer <;> rfl

def call (r : Origin) (m : Option Method) (x : V) : Code Result :=
  match m,x with
  | some .keyFor,.token t => record (.key t t.key) (.text t.key)
  | some .keyFor,_ => .done (.error (typeError r))
  | none,.primitive .undef => issue (.create none)
  | _,_ => submit r m x

theorem call_effect (r m x s) : effect (call r m x) s = invoke s r m x := by
  cases m with
  | some m =>
    cases m with
    | keyFor => cases x <;> rfl
    | intern => exact submitted r (some .intern) x s
  | none =>
    cases x with
    | primitive d =>
      cases d <;> first | rfl | exact submitted r none _ s
    | _ => exact submitted r none _ s

def description : V → Code Result
  | .token t | .wrapped t => record (.description t t.description) (.text t.description)
  | _ => .blocked "no Symbol data"

theorem description_effect (x s) : effect (description x) s = describe s x := by
  cases x <;> rfl

theorem key_without_conversion (r s h) :
    Flow.Runs machine (call r (some .keyFor) (.custom h)) s (.error (typeError r)) s :=
  Flow.Linear.runs_iff.mpr ((call_effect ..).trans (no_coercion r s h))

theorem no_allocation_on_throw (r s) :
    Flow.Runs machine (call r (some .intern) (.custom .throwError)) s (.error .harness) s :=
  Flow.Linear.runs_iff.mpr ((call_effect ..).trans (throw_before_intern r s))

end JsProof.Test262.SymbolRegistryScript.RegistryFlow
