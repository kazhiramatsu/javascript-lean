import Test262DecoratorGroupsLex

/-!
tc39/ecma262#2417 revision 59003ed6. A decorator list is part of
ClassDeclaration or ClassExpression even though it precedes class.
IdentifierReference yield can match the syntactic grammar with Yield off
but is still an early error in strict code. The counterfactual branch is
only for diagnosing the six generated noStrict expectations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Test262.Runtime (Tokens Token Lexeme)

inductive Label where
  | dollar | under | letter | scriptP | joinless | joined | yielding | waiting
  deriving DecidableEq, Repr, Lean.ToExpr

def Label.spell : Label → String
  | .dollar => "$"
  | .under => "_"
  | .letter => "o"
  | .scriptP => "℘"
  | .joinless => "ZW_\u200c_NJ"
  | .joined => "ZW_\u200d_J"
  | .yielding => "yield"
  | .waiting => "await"

def Label.units : Label → Values.Text
  | .scriptP => [0x2118]
  | .joinless => [90,87,95,0x200c,95,78,74]
  | .joined => [90,87,95,0x200d,95,74]
  | x => (bytes x.spell).map Char.toNat

def Label.read (s : String) : Option Label :=
  match s with
  | "$" => some .dollar
  | "_" => some .under
  | "o" => some .letter
  | "℘" => some .scriptP
  | "ZW_\u200c_NJ" => some .joinless
  | "ZW_\u200d_J" => some .joined
  | "yield" => some .yielding
  | "await" => some .waiting
  | _ => none

def Label.readPrivate (s : String) : Option Label :=
  if s == "#$" then some .dollar
  else if s == "#_" then some .under
  else if s == "#o" then some .letter
  else if s == "#℘" then some .scriptP
  else if s == "#ZW_\u200c_NJ" then some .joinless
  else if s == "#ZW_\u200d_J" then some .joined
  else if s == "#yield" then some .yielding
  else if s == "#await" then some .waiting
  else none

theorem Label.roundtrip (n : Label) :
    read n.spell = some n ∧ readPrivate ("#" ++ n.spell) = some n := by
  cases n <;> exact ⟨rfl,rfl⟩

theorem Label.injective {a b : Label} (e : a.spell = b.spell) : a = b := by
  have k := (a.roundtrip).1
  rw [e,b.roundtrip.1] at k
  exact (Option.some.inj k).symm

inductive Form where
  | identifier | parens | call | property | privateRef
  deriving DecidableEq, Repr, Lean.ToExpr

structure Expr where
  form : Form
  name : Label
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev ListAt := List Expr

inductive Scope where
  | functions | aliases | methods
  deriving DecidableEq, Repr, Lean.ToExpr

structure Prelude where
  kind : Scope
  names : List Label
  deriving Repr, Lean.ToExpr

inductive Program where
  | top (setup : Prelude) (expression : Bool) (classList : ListAt)
  | elements (setup : Prelude) (instanceMethods staticMethods fields staticFields : ListAt)
  | inner (privateMethods : List Label) (expression : Bool) (classList : ListAt)
  | accessors (expression : Bool) (publicNames : List Label)
  deriving Repr, Lean.ToExpr

inductive Profile where
  | group | yieldCase | element | nested | accessor
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Only a reference, not a public IdentifierName or PrivateIdentifier,
    is subject to the early error in a strict part of the script. -/
def Expr.yieldRef (e : Expr) : Bool :=
  match e.form with
  | .property | .privateRef => false
  | _ => decide (e.name = .yielding)

def refs : ListAt → Bool
  | [] => false
  | e :: es => e.yieldRef || refs es

def Prelude.yieldBinding (p : Prelude) : Bool :=
  match p.kind with
  | .methods => false
  | _ => p.names.any (fun n => decide (n = .yielding))

def Program.outer : Program → Bool
  | .top p .. | .elements p .. => p.yieldBinding
  | _ => false

def Program.profile : Program → Profile
  | .top _ _ ds => if refs ds then .yieldCase else .group
  | .elements .. => .element
  | .inner .. => .nested
  | .accessors .. => .accessor

/-- Draft strictness versus a counterfactual that exempts only a class
    decorator list outside another class. The element and inner lists
    remain strict in either interpretation. -/
def Program.error (strict exemptOuterList : Bool) (p : Program) : Bool :=
  (strict && p.outer) || match p with
  | .top _ _ ds => (strict || !exemptOuterList) && refs ds
  | .elements _ a b c d => refs a || refs b || refs c || refs d
  | .inner _ _ ds => refs ds
  | .accessors .. => false

theorem strict_reference {d : Expr} (h : d.yieldRef = true) (ds : ListAt)
    (p : Prelude) (expr strict : Bool) :
    (Program.top p expr (d :: ds)).error strict false = true := by
  unfold Program.error
  change (strict && p.yieldBinding || ((strict || !false) && (d.yieldRef || refs ds))) = true
  rw [h]
  cases strict <;> cases p.yieldBinding <;> rfl

theorem exempt_outer (p : Prelude) (expr : Bool) (xs : ListAt) :
    (Program.top p expr xs).error false true = false := rfl

theorem property_names (n : Label) :
    Expr.yieldRef ⟨.property,n⟩ = false ∧ Expr.yieldRef ⟨.privateRef,n⟩ = false := ⟨rfl,rfl⟩

end JsProof.Test262.DecoratorGroups
