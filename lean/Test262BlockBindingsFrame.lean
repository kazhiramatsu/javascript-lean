import Test262EvalLexicalCell
import Test262ObjectBoxValues
import Test262AnnexPropertyRun

/-!
Declarative records are projected per identifier. The lexical chain is persistent, while the address supply, cell store and event log survive restoration. Every successful access uses the existing mutable, immutable and temporal-dead-zone checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

structure Binder where
  name : String
  fixed : Bool
  deriving Lean.ToExpr

def Binder.decl (d : Binder) : EvalLexical.Declaration :=
  ⟨d.name,if d.fixed then .constant else .mutable none⟩

inductive Literal where
  | number (n : Nat)
  | text (v : Text)
  | undef
  | flag (b : Bool)
  deriving Lean.ToExpr

def Literal.val : Literal → V
  | .number n => num n
  | .text t => .primitive (.text t)
  | .undef => .undef
  | .flag b => GeneratorMeta.flag b

inductive Atom where
  | literal (v : Literal)
  | name (x : String)
  deriving Lean.ToExpr

inductive Expr where
  | atom (v : Atom)
  | add (a b : Atom)
  deriving Lean.ToExpr

inductive Event where
  | init (name : String) (site : Nat) (v : V)
  | write (name : String) (site : Nat) (v : V)
  | compared (name : String) (site : Nat) (v : V)
  | entered (id : Nat)
  | caught (name : String) (v : V)
  | returned (v : V)

structure Closure where
  id : Nat
  captured : List Binding

structure State where
  strict : Bool
  env : EvalLexical.State := {}
  log : List Event := []
  nested : Option Closure := none

def State.push (s : State) (d : Binder) : State :=
  {s with env := EvalLexical.enter s.env d.decl}

def State.openBlock (s : State) : List Binder → State
  | [] => s
  | d :: ds => (s.push d).openBlock ds

def restore (outer inner : State) : State :=
  {inner with env := EvalLexical.leave outer.env inner.env}

theorem restored (s t : State) :
    (restore s t).env.active = s.env.active ∧
    (restore s t).env.memory = t.env.memory ∧
    (restore s t).env.next = t.env.next ∧ (restore s t).log = t.log :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem next_block (s : State) (ds : List Binder) :
    (s.openBlock ds).env.next = s.env.next + ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [State.openBlock,ih]
    change s.env.next + 1 + ds.length = s.env.next + (ds.length+1)
    rw [Nat.add_assoc,Nat.add_comm 1]

def State.site (s : State) (x : String) :=
  AsyncNamedScope.get (select x s.env.active)

def State.load (s : State) (x : String) : Option V := do
  let (.ok v,_) ← access s.strict (select x s.env.active) .read s.env.memory | none
  pure v

def State.init (s : State) (x : String) (v : V) : Option State := do
  let i ← s.site x
  let m ← install i v s.env.memory
  pure {s with env := {s.env with memory := m}, log := .init x i v :: s.log}

def State.store (s : State) (x : String) (v : V) : Option State := do
  let i ← s.site x
  let (.ok _,m) ← access s.strict (select x s.env.active) (.write v) s.env.memory | none
  pure {s with env := {s.env with memory := m}, log := .write x i v :: s.log}

def State.compare (s : State) (x : String) (expected : V) : Option State := do
  let i ← s.site x
  let actual ← s.load x
  guard (actual = expected)
  pure {s with log := .compared x i actual :: s.log}

def Atom.eval (s : State) : Atom → Option V
  | .literal v => some v.val
  | .name x => s.load x

def Expr.eval (s : State) : Expr → Option V
  | .atom v => v.eval s
  | .add a b => do ObjectBox.plus (← a.eval s) (← b.eval s)

end JsProof.Test262.BlockBindings
