import JModelRelationTerm

/-!
For instanceof, evaluate the handler on the right object, then invoke
it with the saved left value and the updated heap. Membership tests do
not invoke getters. A primitive right operand fails before key conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

abbrev Op (S A : Type) := Code (Heap S) (Objects.Completion A)

def instanceOf {S : Type} (ops : InstanceOps S) (left : RelationOrder.V) :
    RelationOrder.V → Op S Bool
  | .object i => (lift (fun h => ops.handler h i)).bind fun out =>
      lift fun t => ops.after i left (out,t)
  | _ => .done .typeError

theorem instance_iff {S : Type} {ops : InstanceOps S} :
    Implements machine (instanceOf ops l r) (fun h => ops.run h l r) := by
  intro h out t
  dsimp only
  cases r with
  | object i =>
    rw [instanceOf,Flow.Runs.bind_iff,InstanceOps.run,Assign.bind_some_iff]
    constructor
    · rintro ⟨x,s,first,second⟩
      exact ⟨_,Flow.Runs.action_iff.mp first,Flow.Runs.action_iff.mp second⟩
    · rintro ⟨⟨x,s⟩,first,second⟩
      exact ⟨x,s,Flow.Runs.action_iff.mpr first,Flow.Runs.action_iff.mpr second⟩
  | _ => exact Flow.Effect.Implements.done (Objects.Completion.typeError (A := Bool))

def member {S : Type} (convert : RelationOrder.V → Option Key) (left : RelationOrder.V) :
    RelationOrder.V → Op S Bool
  | .object i => fetch (convert left) fun k => .read fun h =>
      fetch (Objects.search h i k h.nodes.length) fun whereAt => .done (.normal whereAt.isSome)
  | _ => .done .typeError

theorem member_iff {S : Type} {convert : RelationOrder.V → Option Key} :
    Implements machine (member (S := S) convert l r) (fun h => Member.run convert h l r) := by
  intro h out t
  dsimp only
  cases r with
  | object i =>
    rw [member,fetching,Member.run]
    refine Iff.trans ?_ Assign.bind_some_iff.symm
    refine exists_congr fun _ => and_congr Iff.rfl ?_
    rw [Flow.Runs.read_iff,fetching]
    refine Iff.trans ?_ Assign.bind_some_iff.symm
    refine exists_congr fun _ => and_congr Iff.rfl ?_
    rw [Flow.Runs.done_iff]
    exact ⟨fun ⟨e,eq⟩ => congrArg some (Prod.ext e eq),fun eq => Prod.mk.inj (Option.some.inj eq)⟩
  | _ => exact Flow.Effect.Implements.done (Objects.Completion.typeError (A := Bool))

def operator (op : Operator) (left right : RelationOrder.V) : Expr Bool :=
  match op with
  | .instanceOf => instanceOf instanceOps left right
  | .member => if right = .object 20 then .blocked "Unsupported membership target."
      else member keyOf left right

theorem operator_iff {op : Operator} :
    Implements machine (operator op l r) (fun h => operate h l r op) := by
  intro h res t
  dsimp only
  cases op with
  | instanceOf => exact instance_iff
  | member =>
    rw [operator,operate]; split
    · exact Flow.Effect.Implements.blocked _
    · exact member_iff

end JsProof.JSCert.Registered.OperandOrder
