import Test262Unmapped
import Test262DefaultsParse
import Test262GlobalNames

/-!
One non-simple activation. The source can read actuals during initialization,
check or write bindings and argument slots in the body, then inspect a fresh
outer counter. No defaults or checks can invoke user code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

abbrev Tokens := Defaults.Tokens
abbrev Reader (α : Type) := Defaults.Reader α
abbrev lexAll := Defaults.lexAll
abbrev Lit := ArrayScripts.Constant
abbrev Val := Objects.Value
abbrev Frame := ArgumentScripts.Frame
abbrev Store := DescriptorScripts.Store

structure Target where
  callee : Defaults.Callee
  objectMethod : Bool
  assigned : Bool
  deriving Repr, Lean.ToExpr

def Target.classMethod (t : Target) : Bool :=
  match t.callee.site with
  | .method .. => !t.objectMethod
  | _ => false

def Target.deferred (t : Target) : Bool := t.callee.site.deferred

def Target.bodyStrict (t : Target) (strict : Bool) : Bool :=
  t.classMethod || strict

def Target.method (t : Target) : Bool := t.classMethod || t.objectMethod

inductive KeyRef where
  | index (i : Nat)
  | size
  deriving Repr, Lean.ToExpr

inductive Init where
  | literal (value : Lit)
  | argument (key : KeyRef)
  deriving Repr, Lean.ToExpr

structure Formal where
  name : String
  init : Option Init
  deriving Repr, Lean.ToExpr

inductive Access where
  | argument (key : KeyRef)
  | localRef (x : String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | check (lhs : Access) (expected : Lit)
  | set (lhs : Access) (value : Lit)
  deriving Repr, Lean.ToExpr

structure Program where
  counter : String
  target : Target
  params : List Formal
  body : List Command
  actuals : List Lit
  resume : Bool
  expectedCount : Nat
  deriving Repr, Lean.ToExpr

def Program.names (p : Program) : List String := p.params.map Formal.name

def Program.bindings (p : Program) : List String :=
  "arguments" :: p.counter :: p.target.callee.name :: p.names

def Access.valid (names : List String) : Access → Bool
  | .localRef x => Defaults.Read.present x names
  | .argument _ => true

def Command.allowed (names : List String) : Command → Bool
  | .check lhs _ => lhs.valid names
  | .set (.argument .size) _ => false
  | .set lhs _ => lhs.valid names

def Command.isCheck : Command → Bool
  | .check .. => true
  | .set .. => false

def Program.nonSimple (p : Program) : Bool := p.params.any (fun f => f.init.isSome)

def Program.valid (p : Program) : Bool :=
  Defaults.Read.unique p.bindings && p.nonSimple && p.body.any Command.isCheck &&
  p.body.all (Command.allowed p.names) && decide (p.resume = p.target.deferred)

theorem Program.conditions {p : Program} (ok : p.valid = true) :
    p.bindings.Nodup ∧ p.nonSimple = true ∧ p.body.any Command.isCheck = true ∧
    p.body.all (Command.allowed p.names) = true ∧ p.resume = p.target.deferred := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Defaults.Read.unique_iff] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,of_decide_eq_true ok.2⟩

theorem target_strict {t : Target} (isClass : t.classMethod = true) (strict : Bool) :
    t.bodyStrict strict = true := by rw [Target.bodyStrict,isClass]; rfl
end JsProof.Test262.ArgumentDefaults
