import FlowClassicForBudget
import Test262ClassicForUpdateLoop

/-!
Replay the arithmetic and comparison events in exact source order.
Prefix and postfix share the write but expose different completion
values. A body break carries the product before any next increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForUpdate (Event Head Test Body Update Cycle Op Relation)
open ForOf (Exit Scalar Fault)


abbrev Memory := ClassicForUpdate.Frame

def record (event : Event) : Code Memory Unit :=
  .read fun s => .write (s.mark event) (.done ())

def update (op : ClassicForUpdate.Op) : Code Memory Nat :=
  .read fun s => (record (.arithmetic op s.i)).bind fun _ =>
    let value := op.eval s.i
    .read fun t => .write {t with i := value} (.done value)

def count (pre : Bool) : Code Memory Exit :=
  .read fun s => (record (.arithmetic .up s.j)).bind fun _ =>
    .read fun t => .write {t with j := s.j+1}
      (.done (.normal (some (.num (if pre then s.j+1 else s.j)))))

def compare (op : Relation) (rhs : Nat) : Code Memory Bool :=
  .read fun s => (record (.compare op s.i rhs)).bind fun _ => .done (op.test s.i rhs)

def enter : ClassicForUpdate.Head → Code Memory (Except Fault Unit)
  | .start i reset =>
    .read fun s => .write {s with i := i} (.read fun t =>
      .write {t with j := if reset then 0 else t.j} (.done (.ok ())))
  | .createArrow => (record .closure).bind fun _ =>
    .read fun s => .write {s with arrows := s.arrows+1} (.done (.ok ()))
  | .declaration => (record .declaration).bind fun _ => .done (.ok ())

def guardValue : Test → Code Memory (Except Fault Objects.Value)
  | .flag => .read fun s => (record (.flag s.first)).bind fun _ =>
    .done (.ok (.primitive (.flag s.first)))
  | .numeric op rhs => (compare op rhs).bind fun b => .done (.ok (.primitive (.flag b)))

def body : Body → Code Memory Exit
  | .blank => .done (.normal none)
  | .post => count false
  | .pre => count true
  | .declareAndAdd => (record .declaration).bind fun _ => count true
  | .multiplyBreak factor => (update (.scale factor)).bind fun value =>
    .done ((Exit.stop none none).fill (some (.num value)))
  | .multiplyGuard factor target => (update (.scale factor)).bind fun _ =>
    (compare .eq target).bind fun hit =>
      .done (if hit then .raised (.test none) else .normal (some .undef))

def increment : Update → Code Memory (Except Fault Unit)
  | .numeric op => (update op).bind fun _ => .done (.ok ())
  | .off => .read fun s => .write {s with first := false} (.done (.ok ()))

def machine (cycle : Cycle) : Actions Memory where
  init := enter cycle.head
  copy := .done (.ok ())
  test := guardValue cycle.test
  body := body cycle.body
  increment := increment cycle.update

theorem body_eq (b : Body) (s : Memory) :
    effect (body b) s = some (b.run s) := by
  cases b with
  | multiplyGuard k target =>
    rw [body,ClassicForUpdate.Body.run]
    dsimp only [effect,update,compare,record,Flow.Plan.bind,ClassicForUpdate.Frame.branch,
      ClassicForUpdate.Frame.update]
    cases Relation.eq.test (ClassicForUpdate.Op.eval (.scale k) s.i) target <;> rfl
  | _ => rfl

theorem models (cycle : Cycle) : Models (machine cycle) cycle.loop := by
  obtain ⟨head,guard,work,inc⟩ := cycle
  refine ⟨?_,fun _ => rfl,?_,body_eq work,?_⟩
  · intro s; cases head <;> rfl
  · intro s; cases guard <;> rfl
  · intro s; cases inc <;> rfl

end JsProof.Test262.ClassicForUpdateComposition
