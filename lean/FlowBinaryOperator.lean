import FlowBinaryAssign
import FlowBinaryEquality

/-!
Four ways to combine two subplans. A set operation resolves its left
reference instead of evaluating it as a value. Logical operators choose
a result without forcing an unused operand. Eager operators postpone all
conversions until after both operand evaluations have finished.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {p q : Term} {lhs rhs : Effect} {op : Binary}

def eager (op : Operator) (p q : Term) : Term :=
  next p fun x => next q fun y => applyPlan op x y

def combine (strict : Bool) (op : Operator) (left : BinaryScript.Expr) (p q : Term) : Term :=
  match op with
  | .set => assignment strict q left
  | .and => next p fun x => if ObjectBox.truth x then q else value x
  | .or => next p fun x => if ObjectBox.truth x then value x else q
  | .numeric _ | .order _ | .equal .. | .sequence => eager op p q

theorem combine_matches (strict : Bool) (op : Operator) (left : BinaryScript.Expr)
    (first : Implements sys p lhs) (second : Implements sys q rhs) :
    Implements sys (combine strict op left p q)
      (fun h => binary strict lhs rhs h op left) := by
  cases op with
  | set => exact assignment_matches strict left lhs second
  | and =>
    have branch (x : V) : Implements sys (if ObjectBox.truth x then q else value x)
        (fun h => if ObjectBox.truth x then rhs h else done h x) := by
      cases ObjectBox.truth x with
      | true => exact second
      | false => exact value_matches _
    intro s result t
    exact next_matches first branch
  | or =>
    have branch (x : V) : Implements sys (if ObjectBox.truth x then value x else q)
        (fun h => if ObjectBox.truth x then done h x else rhs h) := by
      cases ObjectBox.truth x with
      | true => exact value_matches _
      | false => exact second
    intro s result t
    exact next_matches first branch
  | _ => exact next_matches first fun x => next_matches second fun y => apply_matches _ x y

theorem short_and (first : Flow.Runs sys p h (.ok x) t) (stop : ObjectBox.truth x = false) :
    Flow.Runs sys (combine strict .and left p q) h (.ok x) t := by
  apply next_iff.mpr
  exact .inr ⟨_,_,first,by rw [stop]; exact .done⟩

theorem short_or (first : Flow.Runs sys p h (.ok x) t) (stop : ObjectBox.truth x = true) :
    Flow.Runs sys (combine strict .or left p q) h (.ok x) t := by
  apply next_iff.mpr
  exact .inr ⟨_,_,first,by rw [stop]; exact .done⟩

theorem left_abrupt (op : Operator) (first : Flow.Runs sys p h (.error fault) t) :
    Flow.Runs sys (eager op p q) h (.error fault) t :=
  next_iff.mpr (.inl ⟨_,first,rfl⟩)

theorem right_abrupt (op : Operator) (first : Flow.Runs sys p h (.ok x) t)
    (second : Flow.Runs sys q t (.error fault) u) :
    Flow.Runs sys (eager op p q) h (.error fault) u :=
  next_iff.mpr (.inr ⟨_,_,first,next_iff.mpr (.inl ⟨_,second,rfl⟩)⟩)

theorem operands_iff :
    Flow.Runs sys (eager (.numeric op) p q) h (.ok v) t ↔
    ∃ a s b w, Flow.Runs sys p h (.ok a) s ∧ Flow.Runs sys q s (.ok b) w ∧
      Calculated op w a b (.ok v,t) := by
  rw [eager,next_iff]
  constructor
  · rintro (⟨_,_,bad⟩|⟨a,s,first,tail⟩)
    · cases bad
    rcases next_iff.mp tail with ⟨_,_,bad⟩|⟨b,w,second,rest⟩
    · cases bad
    exact ⟨a,s,b,w,first,second,calculate_plan_iff.mp rest⟩
  · rintro ⟨a,s,b,w,first,second,rest⟩
    exact .inr ⟨a,s,first,next_iff.mpr (.inr ⟨b,w,second,calculate_plan_iff.mpr rest⟩)⟩

end JsProof.Test262.BinaryComposition
