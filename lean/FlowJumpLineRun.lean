import FlowJumpLineLoop

/-!
The inner statement starts with its own label set. An inline outer
target crosses that boundary. An inserted semicolon instead makes
the inner loop consume a transfer with no target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLineComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLine (Job Site readIndex writeIndex current agrees sample)
variable {s t : World} {again nl : Bool} {site : Site} {j : Job} {js ks : List Job}
    {x : Block World V} {a : JumpLine.Action} {p : JumpLine.Program}

def nested (again : Bool) (site : Site) (nl : Bool) : Block World V :=
  let entry := jump again site nl
  let name := site.inner again
  if again then follow (JumpRoute.label name (counted true entry) []) deadWhile
  else JumpRoute.label name (JumpRoute.constant false entry 1 false .undef) []

theorem nested_eq (again site nl) :
    Implements (nested again site nl) (JumpLine.nested again site nl) := by
  cases again with
  | false =>
    exact JumpRoute.label_run (jump_eq false site nl) false 1 false .undef (site.inner false) []
  | true =>
    intro s
    have eq := TryFlowComposition.follow_eq
      (JumpRoute.label_eq (counted_eq (jump_eq true site nl) true) (site.inner true) [])
      dead_eq s
    refine eq.trans ?_
    unfold JumpLine.nested
    rw [ite_eq_left rfl]
    unfold TryFlowComposition.append JumpLine.thenDo
    apply continue_eq
    rintro ⟨out,t⟩
    cases out with
    | normal slot => cases slot <;> rfl
    | _ => rfl

def run (again : Bool) (site : Site) (nl : Bool) :=
  JumpRoute.label site.outer (counted false (nested again site nl)) []

theorem run_eq (again site nl) : Implements (run again site nl) (JumpLine.run again site nl) :=
  JumpRoute.label_eq (counted_eq (nested_eq again site nl) false) site.outer []

theorem result (again site nl s) :
    Trace (run again site nl) s (.normal (some .undef)) (JumpLine.finalState again nl s) :=
  trace_iff.mpr ((run_eq again site nl s).trans (JumpLine.execution ..))

theorem separated (again site s) : effect (run again site true) s ≠ effect (run again site false) s := by
  rw [run_eq,run_eq]
  exact JumpLine.separated again site s

def row (again : Bool) (j : Job) : Code World Unit :=
  (run again j.site j.newline).bind fun
    | .normal (some (.primitive .undef)) => .read fun t =>
      fetch (current again t) fun n => insist (agrees n j.expected) (.done ())
    | _ => .blocked "expected an undefined completion"

theorem row_eq (again j s) :
    store (row again j) s = JumpLine.row again j s := by
  rw [row,store_bind,run_eq,JumpLine.row,JumpLine.execution]
  dsimp only [Bind.bind,Option.bind]
  dsimp only [Objects.Value.undef]
  rw [store,effect,Flow.Linear.lookup]
  cases current again (JumpLine.finalState again j.newline s) with
  | none => rfl
  | some n =>
    dsimp only [Bind.bind,Option.bind]
    rw [test]
    cases agrees n j.expected <;> rfl

theorem row_iff : Trace (row again j) s () t ↔
    Trace (run again j.site j.newline) s (.normal (some .undef)) t ∧
    current again t = some (sample j.newline) ∧ t.reads = s.reads ∧
    agrees (sample j.newline) j.expected = true := by
  rw [Trace,store_trace,row_eq,JumpLine.one,Trace,trace_iff,run_eq]

end JsProof.Test262.JumpLineComposition
