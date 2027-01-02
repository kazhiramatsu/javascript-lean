import FlowJumpBlockRun

/-!
The final if statement short-circuits on the first matching counter.
Only the nested bitwise comparison reads both remaining counters.
A successful guard alone cannot validate the stronger script report.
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

def finish (bad : Bool) : CodeBlock :=
  if bad then .blocked "failing source assertion"
  else .done (.normal (some .undef))

def conclude (nested : Bool) (w : Numbers) : CodeBlock :=
  (read .x).bind fun x =>
    if x = w.x then finish false else
      (read .y).bind fun y =>
        if !nested then finish (decide (y ≠ w.y))
        else if y = w.y then finish false
        else (read .xx).bind fun xx => (read .yy).bind fun yy =>
          finish (ForInEval.both (decide (xx ≠ w.xx)) (decide (yy ≠ w.yy)))

theorem finish_eq (bad s) :
    effect (finish bad) s = if bad then none else some (.normal (some .undef),s) := by
  cases bad <;> rfl

theorem conclude_eq (nested w) :
    Implements (conclude nested w) (JumpBlock.conclude nested w) := by
  intro s
  rw [conclude,sequence,read_eq,JumpBlock.conclude,JumpBlock.test]
  dsimp only [Bind.bind,Option.bind,Numbers.read]
  by_cases h : s.data.x = w.x
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  rw [ite_eq_right h,ite_eq_right h,sequence,read_eq]
  dsimp only [Bind.bind,Option.bind,Store.inspect,Numbers.read]
  cases nested with
  | false =>
    change effect (finish (decide (s.data.y ≠ w.y))) ((s.inspect .x).inspect .y) = _
    exact finish_eq _ _
  | true =>
    have no : (!true) ≠ true := Bool.false_ne_true
    rw [ite_eq_right no,ite_eq_right no]
    by_cases y : s.data.y = w.y
    · rw [ite_eq_left y,ite_eq_left y]; rfl
    rw [ite_eq_right y,ite_eq_right y,sequence,read_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,read_eq]
    exact finish_eq _ _

theorem matched {w : Numbers} (eq : s.data = w) (nested : Bool) :
    Trace (conclude nested w) s (.normal (some .undef)) (s.inspect .x) :=
  trace_iff.mpr ((conclude_eq nested w s).trans (JumpBlock.final_value eq nested))

theorem weak (nested : Bool) (w : Numbers) (same : s.data.x = w.x) :
    Trace (conclude nested w) s (.normal (some .undef)) (s.inspect .x) := by
  rw [Trace,trace_iff,conclude_eq,JumpBlock.conclude,JumpBlock.short same]
  rfl

theorem guard_misses :
    let s := initial .script false false
    let w : Numbers := {y := 1}
    Trace (conclude false w) s (.normal (some .undef)) (s.inspect .x) ∧ s.data ≠ w :=
  ⟨weak false _ rfl,by decide⟩

end JsProof.Test262.JumpBlockComposition
