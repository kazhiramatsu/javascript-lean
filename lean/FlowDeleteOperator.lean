import FlowObjectEffect
import ObjectDeleteOperator

/-!
Delete is an operation on a reference. Resolve its operand just once.
For a property, box the base before converting the raw key. For a super
reference, raise ReferenceError without either conversion. Only the
result of an ordinary removal reaches the strictness check.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.DeleteComposition
open Objects
open Objects.Deletion (Operand Hooks)
open JsProof.Flow.Effect (Implements)
open JsProof.Flow.ObjectEffect (Code Operation lift next atomic chain)

variable {S E Q R : Type} {sys : JsProof.Flow.System (Heap S) Q R}
  {h t : Heap S} {out : Objects.Completion Bool}

def remove (strict : Bool) (i : ObjectId) (k : Key) : Code S Q R Bool :=
  (lift (fun h => Deletion.remove h i k)).bind fun result =>
    .read fun t =>
      let done := Deletion.enforce strict (result,t)
      .write done.2 (.done done.1)

theorem remove_exact (strict : Bool) (i : ObjectId) (k : Key) :
    Implements sys (remove strict i k)
      (fun h => (Deletion.remove h i k).map (Deletion.enforce strict)) :=
  JsProof.Flow.ObjectEffect.map (atomic _) _

def member (ops : Compound.Property.Hooks S) (strict : Bool) (base raw : Objects.Value) :
    Code S Q R Bool :=
  next (lift (fun h => Lineage.coerce ops.realm h base)) fun target =>
    next (lift (fun h => Compound.Property.key ops h raw)) fun k => remove strict target k

theorem member_exact (ops : Compound.Property.Hooks S) (strict : Bool)
    (base raw : Objects.Value) :
    Implements sys (member ops strict base raw)
      (fun h => Deletion.member ops strict h base raw) := by
  unfold member Deletion.member
  apply chain (atomic _)
  intro i
  apply chain (atomic _)
  exact remove_exact _ _

def apply (ops : Hooks S E) (strict : Bool) : Operand E → Code S Q R Bool
  | .value _ => .done (.normal true)
  | .unresolvable _ =>
    if strict then .blocked "strict unqualified delete" else .done (.normal true)
  | .binding env name =>
    if strict then .blocked "strict unqualified delete"
    else lift (fun h => ops.deleteBinding h env name)
  | .property base raw => member ops.property strict base raw
  | .inherited .. => .read fun h =>
    let (err,t) := ops.referenceError h
    .write t (.done (.throwValue err))

theorem apply_exact (ops : Hooks S E) (strict : Bool) (ref : Operand E) :
    Implements sys (apply ops strict ref)
      (fun h => Deletion.apply ops strict h ref) := by
  cases ref with
  | value => exact Implements.done _
  | unresolvable =>
    cases strict
    · exact Implements.done _
    · exact Implements.blocked _
  | binding =>
    cases strict
    · exact atomic _
    · exact Implements.blocked _
  | property => exact member_exact _ _ _ _
  | inherited =>
    intro s a u
    dsimp only [apply,Deletion.apply]
    rw [JsProof.Flow.Runs.read_iff,JsProof.Flow.Runs.write_iff,JsProof.Flow.Runs.done_iff,
      Option.some.injEq,Prod.mk.injEq]

def operator (ops : Hooks S E) (strict : Bool) (eval : Code S Q R (Operand E)) :
    Code S Q R Bool :=
  next eval (apply ops strict)

theorem operator_exact {eval : Code S Q R (Operand E)} {arg : Deletion.Evaluation S E}
    (ops : Hooks S E) (strict : Bool) (operand : Implements sys eval arg) :
    Implements sys (operator ops strict eval) (Deletion.run ops strict arg) := by
  unfold operator Deletion.run
  apply chain operand
  exact apply_exact _ _

theorem operator_iff {eval : Code S Q R (Operand E)} {arg : Deletion.Evaluation S E}
    {ops : Hooks S E} {strict : Bool} (operand : Implements sys eval arg) :
    JsProof.Flow.Runs sys (operator ops strict eval) h out t ↔
      Deletion.Deletes ops strict arg h (out,t) :=
  (operator_exact ops strict operand).trans Deletion.run_iff

def computed (base index : Code S Q R Objects.Value) : Code S Q R (Operand E) :=
  next base fun b => next index fun k => .done (.normal (.property b k))

theorem computed_exact {base index : Code S Q R Objects.Value}
    {left right : Compound.Property.Expression S}
    (first : Implements sys base left) (second : Implements sys index right) :
    Implements sys (computed (E := E) base index) (Deletion.computed left right) := by
  unfold computed Deletion.computed
  apply chain first
  intro b
  apply chain second
  intro k
  exact Implements.done _

end JsProof.Test262.DeleteComposition
