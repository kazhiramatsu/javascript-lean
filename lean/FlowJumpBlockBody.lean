import FlowJumpBlockScope

/-!
An inner break reaches the outer increment only for a local target.
The remaining declaration and the subsequent loop have separate
control boundaries. Labels on single statements start fresh sets.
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

def inner (p : Nested) :=
  let target := if p.localBreak then innerName else outerName
  doZero innerName (follow (label "LABEL_IN_NESTED" (increase .xx))
    (follow (early .xx p.returnsAt)
      (follow (jump (some target)) (label "LABEL_IN_NESTED_2" (increase .yy)))))

theorem inner_eq (p : Nested) : Implements (inner p) (JumpBlock.inner p) := by
  unfold inner JumpBlock.inner
  exact do_eq (followed (label_eq (increase_eq .xx) _)
    (followed (early_eq .xx p.returnsAt)
      (followed (jump_eq _) (label_eq (increase_eq .yy) _)))) _

def prelude : Form → CodeBlock
  | .global n dead =>
    follow (label "LABEL_IN" (set .x n false))
      (follow (jump none) (label "LABEL_IN_2" (set .y dead true)))
  | .called atX child =>
    let middle := match child with
      | none => jump (some outerName)
      | some p => inner p
    follow (label "LABEL_IN" (increase .x)) (follow (early .x atX)
      (follow middle (label "LABEL_IN_2" (increase .y))))

theorem prelude_eq (f : Form) : Implements (prelude f) (JumpBlock.prelude f) := by
  cases f with
  | global n dead =>
    exact followed (label_eq (set_eq .x n false) _)
      (followed (jump_eq none) (label_eq (set_eq .y dead true) _))
  | called n child =>
    unfold prelude JumpBlock.prelude
    apply followed (label_eq (increase_eq .x) _)
    apply followed (early_eq .x n)
    apply followed _ (label_eq (increase_eq .y) _)
    cases child with
    | none => exact jump_eq _
    | some sub => exact inner_eq sub

def primary (f : Form) := doZero outerName (around (follow (prelude f) declaration))

theorem primary_eq (f : Form) : Implements (primary f) (JumpBlock.primary f) :=
  do_eq (around_eq (followed (prelude_eq f) declaration_eq)) outerName

def another : CodeBlock :=
  doZero "LABEL_ANOTHER_LOOP" (.read fun t =>
    .write {t with another := true} (.done (.normal none)))

theorem another_eq : Implements another JumpBlock.another := by
  unfold another JumpBlock.another
  apply do_eq
  intro s;rfl

def main (f : Form) := follow (primary f) (follow another (.done (.normal none)))

theorem main_eq (f : Form) : Implements (main f) (JumpBlock.main f) :=
  followed (primary_eq f) (followed another_eq (fun _ => rfl))

end JsProof.Test262.JumpBlockComposition
