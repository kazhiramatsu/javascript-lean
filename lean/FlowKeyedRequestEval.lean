import FlowKeyedRequestInvoke
import FlowKeyedInsertionSelect

/-!
Resolve the method identity before the key and argument expressions.
Only then check the receiver slot, key and callback and run the actual
insertion. A rejected call retains effects from both arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


def stage (q : KeyedRequest.Request) : Plan Keyed.Insert.Request :=
  .read fun s =>
  fetch (KeyedTable.bound s.data q.name) fun i =>
  (isolate () (site s.data i q.op)).bind fun (a,_) =>
  (leaf q.keyExpr).bind fun k =>
  (argument q.argument).bind fun v =>
    .done ⟨a.owner,q.op,.object i,k,v⟩

theorem stage_eq (q : KeyedRequest.Request) (s : KeyedRequest.State) :
    effect (stage q) s = KeyedRequest.stage s q := by
  rw [stage,effect,KeyedRequest.stage]
  apply lookup_eq;intro i
  rw [Flow.Linear.sequence,isolate_eq,Query.result,site_eq]
  cases KeyedInsert.select s.data i q.op with
  | none => rfl
  | some a =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,leaf_eq]
    apply continue_eq;rintro ⟨k,u⟩
    dsimp only
    rw [Flow.Linear.sequence,argument_eq]
    rfl

theorem stage_iff {q : KeyedRequest.Request} {u : Keyed.Insert.Request} :
    Trace (stage q) s u t ↔ Staged s q u t := by
  rw [Trace,trace_iff,stage_eq,KeyedRequest.stage_iff]

def expression : KeyedRequest.Expr → Plan Reply
  | .base e => data.lift .normal (KeyedTableComposition.start e)
  | .method x c => send x c
  | .insert q => (stage q).bind (KeyedInsertion.answer methods invoke)

theorem eval_eq (e : KeyedRequest.Expr) (s : KeyedRequest.State) :
    effect (expression e) s = eval s e := by
  cases e with
  | base a =>
    rw [expression,lift_eq,KeyedTableComposition.start_eq,eval]
    change (KeyedTable.base s.data a).map _ = _
    cases KeyedTable.base s.data a <;> rfl
  | method => exact send_eq ..
  | insert q =>
    rw [expression,Flow.Linear.sequence,stage_eq,eval]
    apply continue_eq;rintro ⟨u,t⟩
    exact KeyedInsertion.answer_eq invokes u t

theorem evaluated : Trace (expression e) s r t ↔ Evaluated s e r t := by
  rw [Trace,trace_iff,eval_eq,eval_iff]

def normal (e : KeyedRequest.Expr) : Plan V :=
  (expression e).bind fun
    | .normal v => .done v
    | _ => .blocked "expected normal return"

theorem normal_eq (e : KeyedRequest.Expr) (s : KeyedRequest.State) :
    effect (normal e) s = KeyedRequest.normal s e := by
  rw [normal,Flow.Linear.sequence,eval_eq,KeyedRequest.normal]
  apply continue_eq;rintro ⟨r,t⟩
  cases r <;> rfl

end JsProof.Test262.KeyedRequestComposition
