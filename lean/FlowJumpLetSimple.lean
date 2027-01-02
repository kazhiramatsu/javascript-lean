import FlowJumpLetCell

/-!
The shadow binding has a fresh address in the nested scope. Even on
continue, the outer frame is restored before UpdateEmpty. A continue
for the outer label crosses the unlabelled while without a second test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLet (Simple Nested Body initial shadow ticks innerResult output)
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}
  {x : Block World V} {a : JumpLet.Action}

def enter (message : Text) : Code World Unit :=
  .read fun t => .write {t with history := (shadow t message).memory} (.done ())

def localJump (message : Text) : Block World V :=
  .read fun t => (enter message).bind fun _ => .write t (.done (.next none none))

theorem installed (message : Text) (t : World) :
    Trace (enter message) t () {t with history := (shadow t message).memory} ∧
    Trace (LexicalMemory.invoke (shadow t message).capture) (shadow t message).memory
      (.normal (.primitive (.text message))) (shadow t message).memory :=
  ⟨trace_iff.mpr rfl,LexicalMemory.invoke_iff.mpr ⟨(JumpLet.hide t message).2.1,rfl⟩⟩

theorem local_scope (message : Text) (t : World) :
    Trace (localJump message) t (.next none none) t ∧
    (shadow t message).address ≠ t.cell.address ∧
    Trace (LexicalMemory.leave (shadow t message)) (shadow t message).memory
      (.normal (ForOf.Lexical.num t.index)) (shadow t message).memory :=
  ⟨trace_iff.mpr rfl,(JumpLet.hide t message).1,
    LexicalMemory.leave_iff.mpr (JumpLet.hide t message).2.2.1⟩

def post (target : Option String) (text : Option Text) : Block World V :=
  .read fun s => (bump 1).bind fun _ =>
    JumpRoute.finish (fun r => r.fill (num s.total)) (match text with
      | none => .done (.next target none)
      | some message => localJump message)

theorem post_eq (target text) : Implements (post target text) (JumpLet.post target text) := by
  intro s
  unfold post
  rw [effect,sequence,bump_eq]
  cases text <;> rfl

def simple : Simple → Block World V
  | .plain => post none none
  | .named => post (some "label") none
  | .innerBlock text => post none (some text)
  | .viaWhile => JumpRoute.constant true (post (some "label") none) 1 true .undef []

theorem simple_eq (op : Simple) : Implements (simple op) op.action := by
  cases op with
  | plain => exact post_eq none none
  | named => exact post_eq (some "label") none
  | innerBlock text => exact post_eq none (some text)
  | viaWhile => exact JumpRoute.constant_eq (post_eq (some "label") none) true 1 true .undef []

theorem crosses (s : World) :
    Trace (simple .viaWhile) s (.next (some "label") (some (num s.total))) (s.bump 1) :=
  (JumpRoute.constant_iff (post_eq (some "label") none)).mpr
    ⟨1,Nat.le_refl _,JumpLet.crosses s⟩

end JsProof.Test262.JumpLetComposition
