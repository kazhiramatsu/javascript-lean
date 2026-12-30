import Test262StringMethod

/-! ECMA-262 (2025) §§20.2.3.3, 22.1.3.29 and 22.1.3.35.
Resolve String.prototype and the selected intrinsic in each expression.
A fresh plain object, including one with conversion methods, cannot
satisfy the required [[StringData]] check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringIntrinsicCall
open Objects StringHome
open StringMethod (Expected Observed)
open TypedArrayBrands (Reader Tokens)

inductive Input where
  | value (argument : StringHome.Argument)
  | empty
  deriving Lean.ToExpr

def Input.valid : Input → Bool
  | .value a => a.valid
  | .empty => true

def Input.heap : Input → StringHome.World
  | .value a => a.heap
  | .empty => world plain

def Input.actual (i : SymbolId) : Input → Objects.Value
  | .value a => a.thisArg i
  | .empty => .object receiver

structure Row where
  member : Member
  input : Input
  expected : Expected
  deriving Lean.ToExpr

def Row.methodRef (x : Row) : Ref := ⟨.current,x.member⟩
def Row.reply (x : Row) (i : SymbolId) := invoke x.methodRef x.input.heap (x.input.actual i)

def Row.check (x : Row) : Bool :=
  x.input.valid && x.expected.matches (x.reply 0)

structure Row.Holds (x : Row) : Prop where
  valid : x.input.valid = true
  reads : Linked x.input.heap x.methodRef
  completion : ∀ i, Observed (x.reply i) x.expected

theorem symbols (x : Row) (i j : SymbolId) : x.reply i = x.reply j := by
  cases x with
  | mk m input expected =>
    cases input with
    | empty => rfl
    | value a => exact symbol_independent _ a i j

theorem linked_call (x : Row) : Linked x.input.heap x.methodRef := by
  cases x with
  | mk m input expected =>
    cases input with
    | empty => exact linked plain none _
    | value a => exact linked a.node a.data _

theorem row (x : Row) (ok : x.check = true) : x.Holds := by
  obtain ⟨valid,observed⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨valid,linked_call x,fun i => ?_⟩
  rw [symbols x i 0]
  exact StringMethod.observed observed

theorem empty_rejected (m : Member) (i : SymbolId) :
    let x : Row := ⟨m,.empty,.typeError .current⟩
    x.reply i = raise x.input.heap .current ∧
    x.input.heap.node x.input.heap.nodes.length = none ∧
    Read (x.reply i).2 x.input.heap.nodes.length "constructor" (error .current) 2 := by
  have h := thrown plain none .current
  exact ⟨unbranded _ _,h.2.1,by
    change Read (invoke ⟨.current,m⟩ (world plain) (.object receiver)).2 _ _ _ _
    rw [unbranded]
    exact h.2.2⟩

abbrev Program := List Row

def check (p : Program) := !p.isEmpty && p.all Row.check
def Verified (p : Program) := p.isEmpty = false ∧ BigIntMethod.Visits Row.Holds p

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,BigIntMethod.all row ok.2⟩

end JsProof.Test262.StringIntrinsicCall
