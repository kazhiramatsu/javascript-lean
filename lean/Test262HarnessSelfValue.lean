import Test262TryCatchLaws
import Test262AsyncFromSyncSyntax
import Test262IntrinsicOwn

/-!
Lift the harness SameValue proof to object and symbol identity. Ordinary assertion success requires the Boolean true. Sequential object literals allocate different identities even over a nonempty heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def equal : V → V → Bool
  | .primitive x,.primitive y => Harness.same x y
  | .object i,.object j => decide (i = j)
  | .symbol i,.symbol j => decide (i = j)
  | _,_ => false

theorem same_iff (x y : V) : equal x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [equal,Harness.same_iff]

inductive Operation where
  | truth | same | different
  deriving DecidableEq, Lean.ToExpr

def returns (op : Operation) (x y : V) : Bool :=
  match op with
  | .truth => decide (x = flag true)
  | .same => equal x y
  | .different => !equal x y

def Expects (op : Operation) (x y : V) : Prop :=
  match op with
  | .truth => x = flag true
  | .same => x = y
  | .different => x ≠ y

theorem exact_test (op : Operation) (x y : V) : returns op x y = true ↔ Expects op x y := by
  have he : equal x y = decide (x = y) :=
    Bool.eq_iff_iff.mpr ((same_iff ..).trans decide_eq_true_iff.symm)
  cases op <;> simp [returns,Expects,he]

inductive Atom where
  | lit (v : Datum) | fresh | obj | asyncProto
  deriving Lean.ToExpr

def plain : Object := {prototype := some 0}

def eval (strict : Bool) (h : World) : Atom → Option (V × World)
  | .lit d => some (.primitive d,h)
  | .obj => do return (← fetch strict "obj" h,h)
  | .asyncProto => do return (← fetch strict "asyncFunProto" h,h)
  | .fresh => some (.object (h.allocate plain).1,(h.allocate plain).2)

theorem two_fresh (strict : Bool) (h : World) :
    ∃ x y t u, eval strict h .fresh = some (x,t) ∧ eval strict t .fresh = some (y,u) ∧
      returns .different x y = true ∧ returns .same x y = false := by
  have ne : (h.allocate plain).1 ≠ ((h.allocate plain).2.allocate plain).1 := by
    intro eq
    have seen := Heap.node_allocate h plain
    rw [eq,(h.allocate plain).2.allocate_fresh plain] at seen
    cases seen
  refine ⟨_,_,_,_,rfl,rfl,(exact_test ..).mpr ?_,?_⟩
  · intro eq
    exact ne (Value.object.inj eq)
  · change decide ((h.allocate plain).1 = ((h.allocate plain).2.allocate plain).1) = false
    exact decide_eq_false ne

theorem zeros :
    returns .same (num 0) (.primitive (.number .negZero)) = false := by rfl

theorem nan :
    returns .different (.primitive (.number .nan)) (.primitive (.number .nan)) = false := by rfl

end JsProof.Test262.HarnessSelf
