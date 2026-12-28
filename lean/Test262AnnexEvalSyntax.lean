import Test262GeneratorMetaEval
import Test262LexicalDynamicState

/-!
ECMA-262 edition 16 B.3.2.3 and B.3.3. Each if arm containing a function is an implicit singleton block. The admitted switches have exactly one matching case or one default and no other clause. Direct eval in an ordinary function selects its VariableEnvironment. Global direct and indirect eval both select the global environment in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open Values (Text)
open GeneratorMeta (num str)

abbrev V := Objects.Value

inductive Route where
  | procedure | direct | indirect
  deriving Lean.ToExpr

inductive Home where
  | caller | global
  deriving Lean.ToExpr

def Route.home : Route → Home
  | .procedure => .caller
  | .direct | .indirect => .global

inductive Name where
  | f | alternate
  deriving Lean.ToExpr, DecidableEq

def Name.spelling : Name → String
  | .f => "f"
  | .alternate => "_f"

inductive Slot where
  | init | updated | after
  deriving Lean.ToExpr

def Slot.spelling : Slot → String
  | .init => "init"
  | .updated => "updated"
  | .after => "after"

inductive Literal where
  | undef | number (n : Nat) | text (s : Text)
  deriving Lean.ToExpr

def Literal.value : Literal → V
  | .undef => .undef
  | .number n => num n
  | .text s => .primitive (.text s)

inductive Form where
  | block
  | bothLeft | bothRight | leftEmpty | leftSingle | rightEmpty
  | selectedCase | fallback
  deriving Lean.ToExpr

def Form.declarations : Form → List Name
  | .bothLeft => [.f,.alternate]
  | .bothRight => [.alternate,.f]
  | _ => [.f]

inductive Control where
  | direct (name : Name)
  | branch (test : Bool) (yes no : Option Name)
  | single (discriminant : Nat) (selector : Option Nat)

def Form.control : Form → Control
  | .block => .direct .f
  | .bothLeft => .branch true (some .f) (some .alternate)
  | .bothRight => .branch false (some .alternate) (some .f)
  | .leftEmpty | .leftSingle => .branch true (some .f) none
  | .rightEmpty => .branch false none (some .f)
  | .selectedCase => .single 1 (some 1)
  | .fallback => .single 1 none

def Control.choose : Control → Option Name
  | .direct name => some name
  | .branch test yes no => if test then yes else no
  | .single _ none => some .f
  | .single n (some m) => if GeneratorMeta.strict (num n) (num m) then some .f else none

def Form.selected (form : Form) := form.control.choose

theorem selects (form : Form) : form.selected = some .f := by cases form <;> rfl

theorem contains (form : Form) : Name.f ∈ form.declarations := by
  cases form <;> first | exact .head _ | exact .tail _ (.head _)

structure Block where
  form : Form
  result : Literal
  deriving Lean.ToExpr

inductive Source where
  | f | snapshot (target : Slot)
  deriving Lean.ToExpr

inductive Test where
  | identity | functionType | call
  deriving Lean.ToExpr

structure Probe where
  source : Source
  test : Test
  expected : Literal
  deriving Lean.ToExpr

inductive Command where
  | block (b : Block)
  | declare (result : Literal)
  | variableF (n : Nat)
  | save (target : Slot)
  | assertion (q : Probe)
  deriving Lean.ToExpr

abbrev Code := List Command

structure Script where
  snapshot : Option Slot
  prior : Code
  route : Route
  argument : List Text
  following : Code
  deriving Lean.ToExpr

structure Program where
  script : Script
  body : Code
  deriving Lean.ToExpr

end JsProof.Test262.AnnexEval
