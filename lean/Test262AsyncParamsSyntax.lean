import Test262AsyncDelegateSyntax

/-!
A first-order language for parameter initialization in ordinary async
functions and async generators. All variable bindings are explicit.
Uninitialized formals shadow outer names. The body checks its bindings
before the single increment at the end.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams

abbrev Tokens := AsyncDelegate.Tokens
abbrev Reader := AsyncDelegate.Reader
abbrev lexAll := AsyncDelegate.lexAll

inductive Global where
  | counter
  | object
  | methodOwner
  deriving Lean.ToExpr, DecidableEq

abbrev Globals := List (String × Global)

inductive Term where
  | undef | null | nan
  | flag (b : Bool)
  | num (n : Nat)
  | text (units : Values.Text)
  | read (name : String)
  deriving Lean.ToExpr

inductive Default where
  | term (value : Term)
  | increment (counter : String)
  | throwing
  deriving Lean.ToExpr

structure Param where
  name : String
  init : Option Default
  deriving Lean.ToExpr

structure Check where
  name : String
  expected : Term
  deriving Lean.ToExpr

structure Definition where
  params : List Param
  checks : List Check
  deriving Lean.ToExpr

inductive Placement where
  | declaration
  | expression (named : Bool)
  | arrow
  | objectMethod (owner : String)
  | classMethod (expression isStatic : Bool)
  deriving Lean.ToExpr

structure Form where
  generator : Bool
  place : Placement
  deriving Lean.ToExpr

inductive Fault where
  | reference
  | test
  deriving Lean.ToExpr, DecidableEq

inductive Observation where
  | resolve
  | reject (expected : Fault)
  | throws (expected : Fault)
  deriving Lean.ToExpr

inductive Target where
  | length
  | global (name : String)
  deriving Lean.ToExpr

structure Program where
  before : Globals
  form : Form
  definition : Definition
  args : List Term
  observation : Observation
  expectedCount : Nat
  effects : List (Target × Nat)
  deriving Lean.ToExpr

def Program.isAsync (p : Program) : Bool :=
  match p.observation with
  | .throws _ => false
  | _ => true

def Program.globals (p : Program) : Globals :=
  match p.form.place with
  | .objectMethod name => (name,.methodOwner) :: p.before
  | _ => p.before

def globalAt (g : Globals) (x : String) : Option Global :=
  match g with
  | [] => none
  | (y,k)::rest => if x = y then some k else globalAt rest x

theorem object_reassigned (p : Program) (owner : String)
    (assigned : p.form.place = .objectMethod owner) :
    globalAt p.globals owner = some .methodOwner := by
  rw [Program.globals,assigned,globalAt,ite_eq_left rfl]

def Definition.names (d : Definition) := d.params.map Param.name

def arity : List Param → Nat
  | [] => 0
  | ⟨_,none⟩::ps => arity ps + 1
  | ⟨_,some _⟩::_ => 0

theorem arity_le (ps : List Param) : arity ps ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rcases p with ⟨_,(_|_)⟩
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

theorem arity_default (first : List Param) (x : String) (d : Default) (rest : List Param)
    (plain : ∀ p ∈ first, p.init = none) :
    arity (first ++ ⟨x,some d⟩::rest) = first.length := by
  induction first with
  | nil => rfl
  | cons p ps ih =>
    have h := plain p (List.Mem.head _)
    rcases p with ⟨name,init⟩
    dsimp only at h
    cases h
    exact congrArg Nat.succ (ih (fun p hp => plain p (List.Mem.tail _ hp)))

end JsProof.Test262.AsyncParams
