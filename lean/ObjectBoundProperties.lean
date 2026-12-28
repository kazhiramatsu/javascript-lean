import ObjectBoundConstruct

/-! ECMA-262 2025 §§10.2.4, 10.4.1.3, 17.1 and 20.2.3.2.
Bound functions with an ordinary target of exact finite arity. The
target's function prototype, its arity, and the target name have
already been observed by the caller. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundProperties
open Values (Text)

def ascii (s : String) : Text := (bytes s).map Char.toNat

def lengthKey := Key.string (ascii "length")
def nameKey := Key.string (ascii "name")
def prototypeKey := Key.string (ascii "prototype")

inductive Restricted where
  | caller | arguments
  deriving DecidableEq, Repr, Lean.ToExpr

def Restricted.key : Restricted → Key
  | .caller => .string (ascii "caller")
  | .arguments => .string (ascii "arguments")

def label (target : Text) := ascii "bound " ++ target

def info (value : Value) : Descriptor := .data value false false true

def length (n : Nat) := info (.primitive (.number (.ofNat n)))
def name (s : Text) := info (.primitive (.text s))

def make (proto : Option ObjectId) (arity captured : Nat) (targetName : Text) : Object :=
  { prototype := proto
    properties := [(lengthKey,length (arity - captured)),(nameKey,name (label targetName))] }

def forbidden (thrower : ObjectId) : Descriptor :=
  .accessor (some thrower) (some thrower) false true

def intrinsic (root thrower : ObjectId) : Object :=
  { prototype := some root
    properties := [(Restricted.caller.key,forbidden thrower),
      (Restricted.arguments.key,forbidden thrower)] }

variable {proto : Option ObjectId} {arity captured : Nat} {s : Text}

theorem initialized (proto : Option ObjectId) (arity captured : Nat) (s : Text) :
    (make proto arity captured s).prototype = proto ∧
    (make proto arity captured s).extensible = true ∧
    (make proto arity captured s).own lengthKey = some (length (arity - captured)) ∧
    (make proto arity captured s).own nameKey = some (name (label s)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem not_restricted (k : Restricted) :
    (make proto arity captured s).own k.key = none := by cases k <;> rfl

theorem no_prototype_property (proto : Option ObjectId) (arity captured : Nat) (s : Text) :
    (make proto arity captured s).own prototypeKey = none := rfl

theorem inherited (k : Restricted) (root thrower : ObjectId) :
    (intrinsic root thrower).own k.key = some (forbidden thrower) := by cases k <;> rfl

theorem saturated (saturated : arity ≤ captured) :
    (make proto arity captured s).own lengthKey = some (length 0) := by
  rw [(initialized _ _ _ _).2.2.1,Nat.sub_eq_zero_of_le saturated]

end JsProof.Objects.BoundProperties
