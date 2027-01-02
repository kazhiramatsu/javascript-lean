import FlowJumpBlockBody

/-!
Global scripts and ordinary calls share the loop plan. Only an
explicit return marks a returned call. The declaration scope and the
zeroing writes are installed in execution order before the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open JumpGroup (Atom successor)
open JumpBlock (Store Scope Home Alias Form Nested Numbers Act instantiate extra
  initial projected innerName outerName)
variable {s t : Store} {x y : CodeBlock} {a b : Act} {r : TryFlow.Result Atom}
  {p : JumpBlock.Program} {f : Form} {enabled : Bool} {v : Nat} {k : Key}

def call (body : CodeBlock) : CodeBlock :=
  body.bind fun
    | .normal _ => .done (.normal (some .undef))
    | .returned v => .read fun t =>
      .write {t with returned := true} (.done (.normal (some v)))
    | _ => .blocked "unexpected function completion"

theorem call_eq (ok : Implements x a) : Implements (call x) (JumpBlock.call a) := by
  intro s
  rw [call,sequence,ok,JumpBlock.call]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit <;> rfl

def scriptBody (f : Form) :=
  match f.home with
  | .script => main f
  | .procedure => call (main f)

theorem script_eq (f : Form) : Implements (scriptBody f) (JumpBlock.scriptBody f) := by
  unfold scriptBody JumpBlock.scriptBody
  cases f.home with
  | script => exact main_eq f
  | procedure => exact call_eq (main_eq f)

def start (f : Form) (enabled : Bool) : Store := {scope := instantiate f.home enabled}

def zero (nested : Bool) : Code Store Unit :=
  (put .x 0).bind fun _ => (put .y 0).bind fun _ =>
    if nested then (put .xx 0).bind fun _ => put .yy 0 else .done ()

theorem initialized (f : Form) (enabled : Bool) :
    effect (zero f.nested) (start f enabled) = some ((),initial f.home enabled f.nested) := by
  cases f.nested <;> rfl

def run (f : Form) := (zero f.nested).bind fun _ => scriptBody f

theorem run_eq (f : Form) (enabled : Bool) :
    effect (run f) (start f enabled) = JumpBlock.execute enabled f := by
  rw [run,sequence,initialized]
  exact script_eq f _

theorem run_iff :
    Trace (run f) (start f enabled) r t ↔ JumpBlock.execute enabled f = some (r,t) := by
  rw [Trace,trace_iff,run_eq]

theorem global {dead} (enabled : Bool) (small : v ≤ 2^53) :
    Trace (run (.global v dead)) (start (.global v dead) enabled) (.normal (some .undef))
      (projected enabled (.global v dead)) :=
  run_iff.mpr (JumpBlock.abrupt_global _ _ _ small)

theorem returned (hit : Trace (primary f) s (.returned .undef) t) :
    Trace (call (main f)) s (.normal (some .undef)) {t with returned := true} := by
  rw [Trace,trace_iff,call_eq (main_eq f)]
  exact JumpBlock.leaves_both ((primary_eq f s).symm.trans (trace_iff.mp hit))

end JsProof.Test262.JumpBlockComposition
