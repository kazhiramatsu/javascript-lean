import FlowCallbackScript

/-! Step-by-step translation. A throw assertion inspects the heap after
the call. Neither the assertion nor a following statement rolls it back. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.CallbackComposition
open CallbackScripts (Table Realm Statement)
open Flow (Runs)
open Flow.Callback.Profile (machine action modify require Accounts Performs)

variable {fs : Table} {h t : Realm}

def statement (fs : Table) : Statement → Program Unit
  | .declaration .. => .done ()
  | .bind fresh name expr => .read fun s =>
    if fresh || (SearchEffects.lookup s.heap name).isSome then
      (expression fs expr).bind fun v => modify fun t => some (SearchEffects.bindName t name v)
    else .blocked "unbound name"
  | .uninitialized name => modify fun u =>
    if (SearchEffects.lookup u name).isSome then some u else some (SearchEffects.bindName u name .undef)
  | .write receiver property expr =>
    (action fun u => SearchEffects.evalTerm u receiver).bind fun
      | .object i => .read fun s =>
        match property.eval (SearchEffects.project s.heap) with
        | some k =>
          (expression fs expr).bind fun v => modify fun t => SearchEffects.write t i k v
        | none => .blocked "property conversion"
      | _ => .blocked "expected an object"
  | .define property => modify fun u => SearchEffects.define u property
  | .setPrototype name => modify fun u => SearchEffects.setPrototype u name
  | .setMethod base kind program => modify fun u => SearchEffects.setMethod u base kind program
  | .skip c => (call fs c).bind fun
    | .normal _ => .done ()
    | _ => .blocked "uncaught callback exception"
  | .same neg left right =>
    (expression fs left).bind fun x =>
      (expression fs right).bind fun y =>
        require fun _ => ArrayScripts.same neg x y
  | .truth expr => (expression fs expr).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "assertion is not true"
  | .throws e c =>
    (call fs c).bind fun result =>
      require fun t => SearchEffects.matchesError t e result

theorem inspect {next : Flow.Callback.Profile.State CallbackScripts.State → Program Unit} {obs : Option Realm}
    (e : ∀ log, Performs (CallbackScripts.ops fs) h (next ⟨h,log⟩) obs) :
    Performs (CallbackScripts.ops fs) h (.read next) obs := by
  intro log t
  constructor
  · rintro ⟨seen,ran⟩
    exact (e log log t).mp ⟨seen,Flow.Runs.read_iff.mp ran⟩
  · intro good
    obtain ⟨seen,ran⟩ := (e log log t).mpr good
    exact ⟨seen,.read ran⟩

theorem exact_step (s : Statement) :
    Performs (CallbackScripts.ops fs) h (statement fs s) (CallbackScripts.step fs h s) := by
  cases s with
  | declaration => exact .pure
  | uninitialized name | define name | setPrototype name | setMethod name _ _ =>
    rw [statement,CallbackScripts.step]; apply Performs.modify
  | bind fresh name expr =>
    rw [statement,CallbackScripts.step]
    apply inspect
    intro log
    dsimp only
    cases test : fresh || (SearchEffects.lookup h name).isSome with
    | false => exact .blocked _
    | true =>
      apply (expression_exact expr).thenPair
      intro x t
      exact .modify (fun u => some (SearchEffects.bindName u name x))
  | write receiver property expr =>
    rw [statement,CallbackScripts.step]
    apply (Accounts.action (fun u => SearchEffects.evalTerm u receiver)).thenPair
    intro x t
    cases x with
    | object i =>
      apply inspect
      intro log
      dsimp only
      cases key : property.eval (SearchEffects.project t) with
      | none => exact .blocked _
      | some k =>
        apply (expression_exact expr).thenPair
        intro v u
        exact .modify (fun h => SearchEffects.write h i k v)
    | _ => exact .blocked _
  | skip c =>
    rw [statement,CallbackScripts.step]
    apply (call_exact c).thenPair
    intro result t
    cases result with
    | normal => exact .pure
    | _ => exact .blocked _
  | same neg left right =>
    rw [statement,CallbackScripts.step]
    apply (expression_exact left).thenPair
    intro x next
    apply (expression_exact right).thenPair
    intro y after
    exact .require (fun _ => ArrayScripts.same neg x y)
  | truth expr =>
    rw [statement,CallbackScripts.step]
    apply (expression_exact expr).thenPair
    intro v t
    cases v with
    | primitive d =>
      cases d with
      | flag b =>
        cases b with
        | false => exact .blocked _
        | true => exact .pure
      | _ => exact .blocked _
    | _ => exact .blocked _
  | throws e c =>
    rw [statement,CallbackScripts.step]
    apply (call_exact c).thenPair
    intro result t
    exact .require (fun u => SearchEffects.matchesError u e result)

theorem performs {s : Statement} (log) :
    (∃ seen, Runs (machine (CallbackScripts.ops fs)) (statement fs s) ⟨h,log⟩ () ⟨t,seen⟩) ↔
      CallbackScripts.Performs fs h s t :=
  (exact_step s log t).trans (CallbackScripts.step_iff _ _ _ _)

end JsProof.Test262.CallbackComposition
