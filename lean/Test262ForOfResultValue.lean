import Test262ForOfRead

/-!
Iterator result objects in pristine realms. An ordinary object or
regex literal can lack both named properties. A Proxy get trap has a
fresh empty target. Its supported branches test only the property name.
Property absence is distinct from an own data property with undefined.
Only done is coerced to Boolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
inductive Primitive where
  | scalar (v : Scalar)
  | minusZero
  | nan
  | symbol (description : Option Text)
  deriving DecidableEq, Lean.ToExpr

def Primitive.truth : Primitive → Bool
  | .scalar x => x.test
  | .minusZero => Values.Number.negZero.truth
  | .nan => Values.Number.nan.truth
  | .symbol _ => true

inductive Operand where
  | primitive (value : Primitive)
  | object
  deriving DecidableEq, Lean.ToExpr

def Operand.truth : Operand → Bool
  | .primitive x => x.truth
  | .object => true

inductive Slot (α : Type) where
  | absent
  | data (x : α)
  | getter (x : α)
  deriving DecidableEq, Lean.ToExpr

inductive Access where
  | inherited | direct | getter | trap
  deriving DecidableEq, Lean.ToExpr

def Slot.get {α} (fallback : α) : Slot α → Access × α
  | .absent => (.inherited,fallback)
  | .data v => (.direct,v)
  | .getter v => (.getter,v)

inductive Shape where
  | primitive (x : Primitive)
  | ordinary (done : Slot Operand) (value : Slot Scalar)
  | regex
  | proxy (done : Bool) (value : Scalar) (unknown : Fault)
  deriving DecidableEq, Lean.ToExpr

inductive Event where
  | fetchNext (mode : Access)
  | callNext
  | done (mode : Access)
  | value (mode : Access)
  | assign (v : Scalar)
  | redefine
  | getReturn
  deriving DecidableEq

def flag (b : Bool) := Operand.primitive (.scalar (.bool b))

def final : Shape := .ordinary (.data (flag true)) (.data .null)

def project (how : Access) (d : Operand) (x : Access × Scalar) : Pull × List Event :=
  if d.truth then (.done,[.done how])
  else (.item x.2,[.done how,.value x.1])

def extract : Shape → Pull × List Event
  | .primitive _ => (.failed .typeError,[])
  | .ordinary done value =>
    let (how,d) := done.get (.primitive (.scalar .undef))
    project how d (value.get .undef)
  | .regex => project .inherited (.primitive (.scalar .undef)) (.inherited,.undef)
  | .proxy done value _ => project .trap (flag done) (.trap,value)

theorem short_circuit (how : Access) (done : Operand) (x y : Access × Scalar)
    (stop : done.truth = true) :
    project how done x = (.done,[.done how]) ∧
      project how done y = (.done,[.done how]) := by
  rw [project,project,stop]
  exact ⟨rfl,rfl⟩

theorem reads_value (how : Access) (done : Operand) (access : Access) (x : Scalar)
    (next : done.truth = false) :
    project how done (access,x) = (.item x,[.done how,.value access]) := by
  rw [project,next]
  rfl

theorem proxy_true (value : Scalar) (error : Fault) :
    extract (.proxy true value error) = (.done,[.done .trap]) := rfl

theorem proxy_false (value : Scalar) (error : Fault) :
    extract (.proxy false value error) = (.item value,[.done .trap,.value .trap]) := rfl

theorem primitive_error (x : Primitive) :
    extract (.primitive x) = (.failed .typeError,[]) := rfl

theorem ordinary_getter (x : Scalar) :
    extract (.ordinary (.data (flag false)) (.getter x)) =
      (.item x,[.done .direct,.value .getter]) := rfl

theorem inherited (x : Scalar) :
    extract (.ordinary .absent (.data x)) =
      (.item x,[.done .inherited,.value .direct]) := rfl

inductive Head where
  | null | undef | number (n : Nat) | boolean (b : Bool) | object
  deriving DecidableEq, Lean.ToExpr

inductive Base where
  | throws | numberPrototype | booleanPrototype | objectPrototype
  deriving DecidableEq

def Head.base : Head → Base
  | .null | .undef => .throws
  | .number _ => .numberPrototype
  | .boolean _ => .booleanPrototype
  | .object => .objectPrototype

/-- Pristine roots, with a parameterized symbol lookup to expose the
realm assumption. Nullish values fail before consulting any prototype. -/
def getIterator (available : Base → Bool) (x : Head) : Option Fault :=
  match x.base with
  | .throws => some .typeError
  | proto => if available proto then none else some .typeError

theorem pristine (x : Head) :
    getIterator (fun _ => false) x = some .typeError := by cases x <;> rfl

theorem no_lookup (available : Base → Bool) :
    getIterator available .null = some .typeError ∧
    getIterator available .undef = some .typeError := ⟨rfl,rfl⟩

end JsProof.Test262.ForOf.ResultAccess
