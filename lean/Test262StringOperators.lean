import Test262StringBorrow
import ObjectExoticPrimitive

/-! The ordinary numeric hint is used for + with a string on the left.
String.prototype.concat requests the string hint. Both convert the
right object through @@toPrimitive lookup and the generic method order.
A borrowed method can throw a TypeError allocated in another realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringHome
open Objects Conversion
open Values (Text)

inductive Operator where
  | add | concatenate
  deriving Repr, Lean.ToExpr

def Operator.hint : Operator → Option Hint
  | .add => none
  | .concatenate => some .string

def Operator.first : Operator → Member
  | .add => .valueOf
  | .concatenate => .toString

inductive Operand where
  | real (units : Text)
  | copied
  deriving Repr, Lean.ToExpr

def Operand.ref (alias : Ref) (op : Operator) : Operand → Ref
  | .real _ => ⟨.current,op.first⟩
  | .copied => alias

def replacement (op : Operator) (r : Ref) : Object :=
  plain [(PrimitiveHome.key op.first.name,.fresh (.object r.id))]

def Operand.heap (alias : Ref) (op : Operator) : Operand → World
  | .real s => world (wrapper s) (some s)
  | .copied => world (replacement op alias)

def Operand.valid : Operand → Bool
  | .real s => (BoxedBrand.Receiver.string s).valid
  | .copied => true

def ops (r : Ref) : Operations BoxedBrand.Slots where
  get h i k := Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 3
  callable _ v := decide (v = .object r.id)
  call h f this args :=
    if f = .object r.id ∧ this = .object receiver ∧ args = [] then some (invoke r h this)
    else none

theorem dispatch (r : Ref) (h : World) :
    (ops r).call h (.object r.id) (.object receiver) [] =
      some (invoke r h (.object receiver)) := by
  exact ite_eq_left ⟨rfl,rfl,rfl⟩

def convert (r : Ref) (op : Operator) (x : Operand) :=
  Exotic.run (ops (x.ref r op)) Symbols.Constant.toPrimitive.id (x.heap r op)
    op.hint (.object receiver)

theorem copied (r : Ref) (op : Operator) :
    convert r op .copied = some (raise (world (replacement op r)) r.origin) := by
  let h := world (replacement op r)
  have none : (ops r).get h receiver (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal .undef,h) := by cases op <;> rfl
  have read : (ops r).get h receiver (op.hint.getD .number).first = some (.normal (.object r.id),h) :=
    by cases op <;> rfl
  have ok : (ops r).callable h (.object r.id) = true := decide_eq_true rfl
  have call := dispatch r h
  rw [unbranded] at call
  apply Exotic.run_iff.mpr
  exact Exotic.FromObject.fallback none rfl (.thrown (.called read ok call))

def append (left : Text) (out : Reply) : Option Reply :=
  match out.1 with
  | .normal (.primitive (.text right)) =>
    if left.length + right.length ≤ 9007199254740991 then
      some (.normal (.primitive (.text (left ++ right))),out.2)
    else none
  | .normal _ => none
  | _ => some out

def combine (r : Ref) (op : Operator) (left : Text) (x : Operand) : Option Reply := do
  guard (x.valid = true)
  append left (← convert r op x)

theorem borrowed_throws (r : Ref) (op : Operator) (left : Text) :
    combine r op left .copied = some (raise (world (replacement op r)) r.origin) := by
  rw [combine,copied];rfl

def Converted (r : Ref) (op : Operator) (left : Text) (x : Operand) (out : Reply) : Prop :=
  x.valid = true ∧
  (op = .concatenate → Read (x.heap r op) (proto .current) "concat" (concat .current)) ∧
  ∃ t, Exotic.Converts (ops (x.ref r op)) Symbols.Constant.toPrimitive.id
    (x.heap r op) op.hint (.object receiver) t ∧ append left t = some out

theorem converted (ok : combine r op left x = some out) : Converted r op left x out := by
  rw [combine] at ok
  obtain ⟨_,bound,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp rest
  refine ⟨?_,?_,t,Exotic.run_iff.mp hit,done⟩
  · unfold guard at bound
    split at bound
    · assumption
    · cases bound
  · intro _
    cases x with
    | real s => exact concat_read (wrapper s) (some s)
    | copied => exact concat_read (replacement op r) none

end JsProof.Test262.StringHome
