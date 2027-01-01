import FlowDataViewOrder
import FlowLinearIsolate
import Test262DataViewResize

/-!
The resize request first checks the maximum, then consults the
resource decision. The access uses the resulting block, even on
a refused request. Writes validate the exact byte update before
altering the block. No unconstrained NaN encoding is selected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewResizeComposition
open Objects Objects.Resizable Objects.DataViews Flow.Linear DataViewResize

variable {s : Setup} {b t : Block} {id : ObjectId} {n : Nat} {r strict : Bool} {c : Call}
  {entry : Attempt} {e : Event} {p : DataViewResize.Program} {decision : Schedule}
  {record : DataViewResize.Trace}


abbrev Run {S A : Type} := @DataViewFlow.Trace S A

def adjust (id : ObjectId) (n : Nat) (r : Bool) : Code Block Bool :=
  .read fun b =>
    if n ≤ b.maximum then
      if r then .write (resized id b n) (.done true) else .done false
    else .done false

theorem adjust_eq (id : ObjectId) (n : Nat) (r : Bool) (b : Block) :
    effect (adjust id n r) b = some (Resizable.resize id b n r) := by
  rw [adjust,effect,Resizable.resize]
  by_cases size : n ≤ b.maximum
  · rw [ite_eq_left size,decide_eq_true size];cases r <;> rfl
  · rw [ite_eq_right size,decide_eq_false size,Bool.and_false];rfl

theorem adjust_iff {answer : Bool} :
    Run (adjust id n r) b answer t ↔ Resize id b n r (answer,t) := by
  rw [Run,DataViewFlow.Trace,trace_iff,adjust_eq,Option.some.injEq,resize_iff]

def access (a : Access) : Code Block Effect :=
  if a.op.write then
    fetch a.update fun w =>
      if w.variableNaN then .blocked "variable NaN encoding"
      else .read fun b => .write {b with data := w.span.write w.word b.data} (.done (.write w))
  else .read fun b => .done (.read (a.op.format.decode (a.span.read b.data)))

theorem access_eq (a : Access) (b : Block) :
    effect (access a) b = (perform b a).map (fun e => (e,e.commit b)) := by
  rw [access,perform]
  split
  · cases a.update with
    | none => rfl
    | some w =>
      dsimp only [fetch,Option.bind]
      cases w.variableNaN <;> rfl
  · rfl

def payload (c : Call) : DataViewFlow.Coerce Unit Objects.Value :=
  match c.value with
  | none => .done (.error .typeError)
  | some x => .done (x.convert c.op.format.big)

def prepareAccess (s : Setup) (c : Call) (b : Block) :=
  DataViewFlow.ordered s.slots receiver c.op (c.inputs b) (.done (.ok c.index)) (payload c)

theorem prepare_eq (s : Setup) (c : Call) (b : Block) :
    effect (prepareAccess s c b) () = some (c.ready s b) := by
  apply DataViewFlow.ordered_eq
  · intro u; cases u; rfl
  · intro u; cases u
    dsimp only [payload,Call.inputs]
    cases c.value <;> rfl

def operate (s : Setup) (c : Call) : Code Block Effect :=
  .read fun b => (isolate () (prepareAccess s c b)).bind fun pair =>
    match pair.1 with
    | .error e => .done (.failed e)
    | .ok a => access a

theorem operate_eq (s : Setup) (c : Call) (b : Block) :
    effect (operate s c) b = (execute s b c).map (fun e => (e,e.commit b)) := by
  rw [operate,effect,Flow.Linear.sequence,isolate_eq,prepare_eq,execute]
  cases c.ready s b with
  | mk result marker =>
    cases result with
    | error => rfl
    | ok a => exact access_eq a b

end JsProof.Test262.DataViewResizeComposition
