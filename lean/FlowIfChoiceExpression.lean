import FlowIfChoiceConditional
import FlowTryFlowRun
import FlowClassBoxing
import FlowLinearIsolate
import Test262IfChoiceSemantics

/-!
A constructor first converts the operand, then allocates and registers
the fresh wrapper. Function creation allocates the function and its
prototype even when the body is not invoked. Only a successful direct
eval appends an entry to the private evaluation log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IfChoiceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open IfChoice (Store Scope V Wrapper Body Leaf Stmt)
open GeneratorMeta (truth flag num key)
variable {s t : Store} {scope : Scope} {e : IfChoice.Expr} {p : Stmt} {r : TryFlow.Result V}

def construct (w : Wrapper) (v : Values.Datum) : Code Store (Except V V) :=
  fetch (w.convert v) fun x =>
    .read fun s => (isolate s.world (Flow.ObjectWrapper.wrap ObjectBox.realm (.primitive x))).bind
      fun result => match result with
      | (.normal i,world) => .write {s with world} (.done (.ok (.object i)))
      | _ => .blocked "constructor did not create a primitive wrapper"

theorem construct_eq (w v s) : effect (construct w v) s =
    (IfChoice.box w v s.world >>= fun p => some (.ok p.1,{s with world := p.2})) := by
  rw [construct,IfChoice.box,Flow.Linear.lookup]
  cases w.convert v with
  | none => rfl
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    rw [effect,sequence,isolate_eq,Flow.ObjectWrapper.wrap_effect]
    unfold Objects.Assign.freshBox
    change _ = (_ >>= _)
    cases Objects.Assign.wrapper ObjectBox.realm.wrapperPrototype (.primitive x) <;> rfl

def allocate (obj : Objects.Object) : Code Store Nat :=
  .read fun s =>
    let pair := s.world.allocate obj
    .write {s with world := pair.2} (.done pair.1)

def closure (named : Bool) : Code Store V :=
  .read fun s =>
    let i := s.world.nodes.length
    let name := if named then "__func" else ""
    (allocate (GeneratorMeta.fn ObjectBox.Brand.function.prototype name 0
      [GeneratorMeta.link (i+1) true])).bind fun id =>
    (allocate {
      prototype := some ObjectBox.Brand.ordinary.prototype
      properties := [(key "constructor",.data (.object id) true false true)]}).bind fun _ =>
      .done (.object id)

theorem closure_eq (named s) :
    effect (closure named) s = some ((IfChoice.function named s.world).1,
      {s with world := (IfChoice.function named s.world).2}) := rfl

def probe (localName : Scope) : IfChoice.Expr → Code Store (Except V V)
  | .literal v => .done (.ok (.primitive v))
  | .construct w v => construct w v
  | .closure named call body =>
    (closure named).bind fun fn =>
      if call then .read fun h => .write {h with called := h.called+1} (.done body.result)
      else .done (.ok fn)
  | .negate operand => (probe localName operand).bind fun
    | .error x => .done (.error x)
    | .ok x => .done (.ok (flag (!truth x)))
  | .direct code => fetch (IfChoice.inner code) fun b =>
    .read fun h => .write {h with evals := (code,b)::h.evals} (.done (.ok (flag b)))
  | .countNe n => .read fun s => fetch s.counter fun current =>
    .done (.ok (flag (!GeneratorMeta.strict (num current) (num n))))
  | .caughtNe x => fetch localName fun v =>
    .done (.ok (flag (!GeneratorMeta.strict v (.primitive x))))

theorem probe_eq (scope e s) : effect (probe scope e) s = IfChoice.Expr.eval scope e s := by
  induction e with
  | literal => rfl
  | construct w v =>
    rw [probe,construct_eq,IfChoice.Expr.eval]
    cases IfChoice.box w v s.world with
    | none => rfl
    | some p => cases p; rfl
  | closure named call body =>
    rw [probe,sequence,closure_eq]
    cases call <;> rfl
  | negate operand ih =>
    rw [probe,sequence,ih,IfChoice.Expr.eval]
    apply continue_eq
    rintro ⟨v,t⟩; cases v <;> rfl
  | direct code => rw [probe,IfChoice.Expr.eval,Flow.Linear.lookup];rfl
  | countNe n => rw [probe,effect,IfChoice.Expr.eval,Flow.Linear.lookup];rfl
  | caughtNe v => rw [probe,IfChoice.Expr.eval,Flow.Linear.lookup];rfl

theorem evaluated {result : Except V V} :
    Trace (probe scope e) s result t ↔ IfChoice.Expr.eval scope e s = some (result,t) := by
  rw [Trace,trace_iff,probe_eq]

end JsProof.Test262.IfChoiceComposition
