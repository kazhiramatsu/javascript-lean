import Test262ClassFresh

/-!
Literal and dynamically compiled class factories. The accepted class
body is closed except for this and explicitly bound parameters. The two
calls retain separate generation sites and a realm of origin. In the
foreign Function case the returned object receives a realm handle whose
identity is checked when the later assertion reads it.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

abbrev Ts := Classes.Tokens

inductive Tokens where
  | plain (source : Ts)
  | template (lead : Ts) (text : String) (inside tail : Ts)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Origin where
  | literal
  | direct
  | alias
  | dynamic
  | foreignFunction
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Domain where
  | main | first | second
  deriving Repr, DecidableEq, Lean.ToExpr

structure Builder where
  name : String
  origin : Origin
  instanceResult : Bool
  items : List Fresh.Item
  deriving Repr, DecidableEq, Lean.ToExpr

structure Use where
  name : String
  domain : Domain
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | realm (domain : Domain)
  | member (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | action (q : Fresh.Call)
  | compare (l r : Fresh.Expr)
  | throws (expected : Expected) (q : Fresh.Call)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  factory : Builder
  first : Use
  second : Use
  commands : List Command
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.realms (p : Program) : Bool :=
  p.first.domain != .main || p.second.domain != .main

def Command.observed : Command → Bool
  | .throws .. | .compare .. => true
  | _ => false

def simpleAccess (item : Fresh.Item) : Bool :=
  match item.body with
  | .access a => a.base != .captured && (match a.op with
    | .invoke (some _) => false
    | _ => true)
  | _ => false

def closedPrivate (item : Fresh.Item) : Bool :=
  match item.role,item.body with
  | .field,.constant _ | .getter,.constant _ | .method,.constant _ => true
  | .setter,.save key => key != "realm"
  | _,_ => false

def closed (items : List Fresh.Item) : Bool :=
  Fresh.validLevel [] items &&
    match items with
    | [member,access] =>
      member.hidden && !access.hidden && access.role == .method &&
        member.isStatic == access.isStatic && access.label != "realm" &&
        closedPrivate member && simpleAccess access
    | _ => false

def Builder.valid (f : Builder) : Bool :=
  closed f.items && f.items.all (fun m => m.isStatic != f.instanceResult)

def Program.valid (p : Program) : Bool :=
  p.factory.valid && p.commands.any Command.observed &&
  Fresh.distinct [p.factory.name,p.first.name,p.second.name]

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v :=
  Fresh.splitBind ok

theorem observed {p : Program} (ok : p.valid = true) :
    p.factory.valid = true ∧ p.commands.any Command.observed = true := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1
end JsProof.Test262.Classes.Factory
