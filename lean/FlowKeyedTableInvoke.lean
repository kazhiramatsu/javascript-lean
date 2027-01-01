import FlowKeyedTableResolve

/-!
Select the callee first, evaluate arguments in that state and
commit only the targeted table after running the actual method.
The profile blocks an invalid brand. An invalid weak insertion
is instead a TypeError with all observable tables preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def invokePlan (t : Target) (m : Method) (args : List V) : Plan Reply :=
  .read fun s =>
  fetch (s.table t.id) fun table =>
    insist (decide (table.kind = t.kind)) <|
    fetch (request args m) fun req =>
    insist (decide (req.method t.kind = m)) <|
    (isolate table.entries (KeyedMethods.method s.reg t.kind t.id req)).bind fun result =>
      .write (s.save t.id t.kind result.2) (.done result.1)

theorem invoke_eq (s : KeyedTable.State) (target : Target) (m : Method) (args : List V) :
    effect (invokePlan target m args) s = invoke s target m args := by
  rw [invokePlan,effect,Flow.Linear.lookup,invoke]
  apply continue_eq
  intro table
  rw [Flow.Linear.test]
  apply continue_eq
  intro _
  rw [Flow.Linear.lookup]
  apply continue_eq
  intro req
  rw [Flow.Linear.test]
  apply continue_eq
  intro _
  rw [Flow.Linear.sequence,isolate_eq,KeyedMethods.method_eq]
  cases Keyed.run s.reg target.kind target.id table.entries req <;> rfl

theorem invoked : Trace (invokePlan target m args) s out t ↔ Invoked s target m args out t := by
  rw [Trace,trace_iff,invoke_eq,invoke_iff]

theorem entered {W A : Type}
    (ok : Trace (invokePlan target m args) s out t)
    (body : ObjectId → Code W (Objects.Completion A)) :
    KeyedGate.invoke (slots s) target.kind (.object target.id) body = body target.id := by
  obtain ⟨_,_,_,present,_⟩ := invoked.mp ok
  apply KeyedGate.accepted
  rw [slots,present];rfl

theorem frame (ok : Trace (invokePlan target m args) s out t) :
    t.heap = s.heap ∧ t.symbols = s.symbols ∧
    ∀ j, target.id ≠ j → t.table j = s.table j :=
  (invoked.mp ok).frame

theorem invalid (ok : Trace (invokePlan target m args) s .typeError t) :
    (∃ k v, request args m = some (.store k v) ∧ Keyed.keyFor s.reg target.kind k = none) ∧
    ∀ j, t.table j = s.table j :=
  (invoked.mp ok).invalid

def send (id : ObjectId) (c : Call) : Plan Reply :=
  .read fun s =>
  (isolate () (targetOf s id c)).bind fun got =>
    (gather atom c.args).bind (invokePlan got.1 c.method)

theorem send_eq (s : KeyedTable.State) (id : ObjectId) (c : Call) :
    effect (send id c) s = call s id c := by
  rw [send,effect,Flow.Linear.sequence,isolate_eq,Query.result,target_eq,call]
  cases select s id c with
  | none => rfl
  | some got =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,gather_eq atom_eq]
    apply continue_eq
    rintro ⟨v,t⟩
    exact invoke_eq ..

theorem called : Trace (send i c) s out t ↔ Called s i c out t := by
  rw [Trace,trace_iff,send_eq,call_iff]

end JsProof.Test262.KeyedTableComposition
