import FlowBindingMachine
import Test262AsyncPatternThrow

/-! A setup failure happens outside the assertion around the call.
    A successful binding suspends the generator. Only the expected
    abrupt binding completion continues to the assertions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPatternThrowComposition
open AsyncPatternThrow
open BindingComposition (Reply Task machine expansion Code atomic atomStep chain next value Exact
  sequence_exact setup_exact binding_exact test_exact)
open Destructuring (entryState test global)
open Flow (Runs)

abbrev Plan := Flow.Plan Store Task Reply
variable {p : AsyncPatternThrow.Program} {s t u : Store} {v : Val}

def before (p : AsyncPatternThrow.Program) : Code Val :=
  next (BindingComposition.sequence .setup p.setup) fun _ =>
    next (atomStep (Destructuring.publishHolder p.form.site)) fun _ =>
    next (atomStep (Destructuring.expression "" p.argument)) fun arg =>
    next (atomStep (Destructuring.log .invoked)) fun _ =>
    next (atomStep (Destructuring.scope p.call)) fun _ => .done (.ok arg)

theorem before_exact (p : AsyncPatternThrow.Program) :
    Exact machine (before p) (prepare p) :=
  chain (sequence_exact setup_exact _) fun _ =>
    chain (atomic _) fun _ => chain (atomic _) fun arg =>
      chain (atomic _) fun _ => chain (atomic _) fun _ => value arg

theorem prepared :
    Runs machine (before p) (entryState p.call) (.ok v) s ↔ Prepared p v s :=
  (before_exact p).trans prepare_iff

def invoke (p : AsyncPatternThrow.Program) (v : Val) : Code Unit :=
  next (BindingComposition.destructure p.pattern v) fun _ =>
    atomStep (Destructuring.log .suspended)

theorem invoke_exact (p : AsyncPatternThrow.Program) (v : Val) :
    Exact machine (invoke p v) (callBody p v) :=
  chain (binding_exact _ _) fun _ => atomic _

theorem failure {e : Runtime.Error} :
    Runs machine (invoke p v) s (.error e) t ↔
      (Destructuring.bindValue p.pattern v).run s = some (.error e,t) :=
  (invoke_exact p v).trans call_abrupt

def expectThrow (p : AsyncPatternThrow.Program) (v : Val) : Plan Unit :=
  (invoke p v).bind fun
  | .ok () => .blocked "generator was suspended normally"
  | .error e =>
    if e = p.expected then .done () else .blocked "wrong binding exception"

theorem caught :
    Runs machine (expectThrow p v) s () t ↔
      Runs machine (invoke p v) s (.error p.expected) t := by
  rw [expectThrow,Runs.bind_iff]
  constructor
  · rintro ⟨result,mid,run,last⟩
    cases result with
    | ok => cases last
    | error e =>
      dsimp only at last
      split at last
      next eq => cases last; cases eq; exact run
      next => cases last
  · intro run
    exact ⟨_,_,run,by dsimp only; rw [ite_eq_left rfl]; exact .done⟩

def interrupt (p : AsyncPatternThrow.Program) : Plan Unit :=
  (before p).bind fun
  | .error _ => .blocked "argument or setup failed before binding"
  | .ok v => expectThrow p v

theorem interrupted :
    Runs machine (interrupt p) (entryState p.call) () t ↔ Stopped p t := by
  rw [interrupt,Runs.bind_iff]
  constructor
  · rintro ⟨result,mid,first,last⟩
    cases result with
    | error => cases last
    | ok v => exact ⟨v,mid,prepared.mp first,failure.mp (caught.mp last)⟩
  · rintro ⟨v,s,pre,failed⟩
    exact ⟨_,s,prepared.mpr pre,caught.mpr (failure.mpr failed)⟩

end JsProof.Test262.AsyncPatternThrowComposition
