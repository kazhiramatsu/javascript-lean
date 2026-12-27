import Test262RuntimeLex
import Test262RealmNames
import Test262Source
import Test262Assert

/-!
A single invocation in a fresh Test262 Script. Class methods must be
selected by their exact constructor or prototype path. Ordinary and
generator functions may be declarations or assigned expressions.
The grammar admits simple parameters, defaults and trailing commas.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def lexAll (s : String) : Result Tokens :=
  match Runtime.Lex.scan false ((bytes s).length+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "parameter token"

theorem scanned {body ts} (ok : lexAll body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  unfold lexAll at ok
  cases done : Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => rw [done] at ok; cases ok
  | some items => rw [done] at ok; cases ok; exact Runtime.Lex.scan_sound done

-- The only object literals are fresh, distinct top-level allocations.
-- Their original, non-redeclared variable names serve as stable IDs.
inductive Item where
  | undef | null | nan
  | flag (b : Bool)
  | num (n : Nat)
  | text (s : Text)
  | obj (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Input where
  | constant (v : Item)
  | localRef (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Initializer where
  | atom (input : Input)
  | increment (name : String)
  | throwHarness
  deriving Repr, DecidableEq, Lean.ToExpr

structure Formal where
  name : String
  init : Option Initializer
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Site where
  | ordinary | generator | arrow
  | method (isStatic gen : Bool) (member : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.deferred : Site → Bool
  | .generator | .method _ true _ => true
  | _ => false

structure Callee where
  name : String
  site : Site
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  left : Input
  right : Input
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | check (a : Assertion)
  | increment (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | reference | harness
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  args : List Input
  resume : Bool
  catches : Option Expected
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Post where
  | check (a : Assertion)
  | arity (value : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Globals := List (String × Item)

structure Program where
  setup : Globals
  callee : Callee
  params : List Formal
  body : List Action
  call : Call
  aliasName : Option String
  post : List Post
  deriving Repr, DecidableEq, Lean.ToExpr

-- Only unmodified own method slots and a direct function reference occur.
def Callee.path (c : Callee) : List Lexeme :=
  .word c.name :: match c.site with
    | .method true _ key => [.dot,.word key]
    | .method false _ key => [.dot,.word "prototype",.dot,.word key]
    | _ => []

-- ECMA-262 (2025) 15.1.5, excluding rest parameters.
def arity : List Formal → Nat
  | [] => 0
  | ⟨_,some _⟩ :: _ => 0
  | ⟨_,none⟩ :: rest => arity rest + 1

theorem arity_until (before after : List Formal) (name init)
    (plain : ∀ f ∈ before, f.init = none) :
    arity (before ++ ⟨name,some init⟩ :: after) = before.length := by
  induction before with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨n,v⟩ := f
    have clean : v = none := plain _ (.head _)
    cases clean
    rw [List.cons_append,arity,ih (fun g h => plain g (.tail _ h))]
    rfl

theorem arity_plain (params : List Formal) (plain : ∀ f ∈ params, f.init = none) :
    arity params = params.length := by
  induction params with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨n,v⟩ := f
    have clean : v = none := plain _ (.head _)
    cases clean
    rw [arity,ih (fun g h => plain g (.tail _ h))]
    rfl

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩
end JsProof.Test262.Defaults
