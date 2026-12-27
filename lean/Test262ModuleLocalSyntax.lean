import ObjectGlobalBindingRules
import Test262ModuleSyntax
import Test262ClassRead
import Test262GlobalNames
import Test262Assert

/-!
A source text module with no requests. Only declarations, assignment
and observations are executable. The shared Module Record construction
checks declaration conflicts and local export names before evaluation.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleLocal
open Values Objects Objects.TopLevel

abbrev Tokens := Classes.Tokens
abbrev Reader (α : Type) := Classes.Read α
abbrev lexAll := Classes.lexAll

def nameAllowed (x : String) : Bool :=
  x == "__proto__" || Realm.scriptIdentifier x

def key (name : String) : Key := .string ((bytes name).map Char.toNat)

theorem proto_key : key "__proto__" = Prototypes.legacyKey := rfl

inductive Expr where
  | literal (v : Datum)
  | binding (name : String)
  | receiver
  | global
  | parent
  | inherited
  | hasOwn (name : String)
  deriving Repr, Lean.ToExpr

inductive Stmt where
  | declare (kind : Objects.TopLevel.Kind) (name : String) (initial : Option Expr)
  | update (name : String) (rhs : Expr)
  | observe (equal : Bool) (left right : Expr)
  | publish (name external : String)
  | empty
  deriving Repr, Lean.ToExpr

-- Executable code is kept in Stmt. These projections are for the static
-- checks only. The general module evaluator cannot assume the effects.
def Stmt.info : Stmt → Modules.Item
  | .declare _ x _ => .declaration x .unsupported
  | .publish x y => .publish y x
  | .empty => .effect .pure
  | _ => .effect .unsupported

abbrev Program := List Stmt

def record (ss : Program) : Modules.Record := Modules.record (ss.map Stmt.info)

def declared (ss : Program) : Bool := Modules.admissible (record ss)

def initial : Env := ⟨{prototype := some 0},[]⟩

-- Only absent global names or the inherited __proto__ are observable.
-- The local environment of a successful run never writes the global.
def Expr.eval (env : Env) : Expr → Option Objects.Value
  | .literal v => some (.primitive v)
  | .binding x => env.read .module (key x)
  | .receiver => some (TopLevel.Goal.thisValue 1 .module)
  | .global => some (.object 1)
  | .parent => some (Prototypes.encode env.target.prototype)
  | .inherited =>
    if (env.target.own Prototypes.legacyKey).isNone && env.target.prototype.isSome then
      some (Prototypes.encode env.target.prototype)
    else none
  | .hasOwn x =>
    if nameAllowed x then some (.primitive (.flag (env.target.own (key x)).isSome)) else none

def agrees (equal : Bool) : Objects.Value → Objects.Value → Bool
  | .primitive a,.primitive b => Harness.accepts (some equal) a b
  | a,b => decide (decide (a = b) = equal)

inductive Satisfied (equal : Bool) : Objects.Value → Objects.Value → Prop where
  | scalar : Harness.Returns (some equal) x y → Satisfied equal (.primitive x) (.primitive y)
  | identity : decide (i = j) = equal → Satisfied equal (.object i) (.object j)
  | left : equal = false → Satisfied equal (.object i) (.primitive y)
  | right : equal = false → Satisfied equal (.primitive x) (.object j)
  | sym : decide (i = j) = equal → Satisfied equal (.symbol i) (.symbol j)
  | symLeft : equal = false → Satisfied equal (.symbol i) (.primitive y)
  | symRight : equal = false → Satisfied equal (.primitive x) (.symbol j)
  | distinctLeft : equal = false → Satisfied equal (.symbol i) (.object j)
  | distinctRight : equal = false → Satisfied equal (.object i) (.symbol j)

theorem agreed {b x y} (ok : agrees b x y = true) : Satisfied b x y := by
  cases x <;> cases y
  · exact .scalar ((Harness.accepts_iff ..).mp ok)
  · exact .right (of_decide_eq_true ok).symm
  · exact .symRight (of_decide_eq_true ok).symm
  · exact .left (of_decide_eq_true ok).symm
  · rename_i i j
    have e : decide (Objects.Value.object i = .object j) = b := of_decide_eq_true ok
    simp only [Objects.Value.object.injEq] at e
    exact .identity e
  · exact .distinctRight (of_decide_eq_true ok).symm
  · exact .symLeft (of_decide_eq_true ok).symm
  · exact .distinctLeft (of_decide_eq_true ok).symm
  · rename_i i j
    have e : decide (Objects.Value.symbol i = .symbol j) = b := of_decide_eq_true ok
    simp only [Objects.Value.symbol.injEq] at e
    exact .sym e

end JsProof.Test262.ModuleLocal
