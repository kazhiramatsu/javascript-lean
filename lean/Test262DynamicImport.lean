import Test262ModuleDynamicSyntax
import TestNegativeImports

/-!
ECMA-262 (2025) §§13.3 and 13.3.10. A positive grammar for literal specifiers, nested calls, optional empty options objects and trailing commas. Each import has one or two AssignmentExpressions. The projection to the negative checker proves a necessary condition only. The positive reader must still consume the entire script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicSyntax
open Values
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

structure Tail where
  options : Bool
  trailing : Bool
  deriving Repr

inductive Expr where
  | literal (specifier : Text) (tail : Tail)
  | nested (inner : Expr) (tail : Tail)
  deriving Repr

def Expr.depth : Expr → Nat
  | .literal .. => 1
  | .nested inner _ => inner.depth + 1

def Expr.base : Expr → Text
  | .literal text _ => text
  | .nested inner _ => inner.base

def Expr.tails : Expr → List Tail
  | .literal _ tail => [tail]
  | .nested inner tail => inner.tails ++ [tail]

theorem Expr.positive (e : Expr) : 0 < e.depth := by
  cases e <;> exact Nat.zero_lt_succ _

theorem Expr.count (e : Expr) : e.tails.length = e.depth := by
  induction e with
  | literal => rfl
  | nested inner tail ih => rw [tails,List.length_append,ih]; rfl

def Tail.site (t : Tail) : Negative.Imports.Site :=
  let args : List Negative.Imports.Item :=
    if t.options then [.expression,.expression] else [.expression]
  ⟨false,[],some args,.value,false⟩

theorem Tail.permitted (t : Tail) (strict : Bool) :
    Negative.Imports.Permitted strict t.site := by
  obtain ⟨opts,_⟩ := t
  cases opts with
  | false => exact ⟨rfl,.evaluation,.one .ordinary,.value⟩
  | true => exact ⟨rfl,.evaluation,.two .ordinary .ordinary,.value⟩

theorem Tail.check (t : Tail) (strict : Bool) :
    Negative.Imports.violation strict t.site = none :=
  Negative.Imports.violation_iff.mpr (t.permitted strict)

theorem Expr.permitted (e : Expr) (strict : Bool) :
    ∀ t ∈ e.tails, Negative.Imports.Permitted strict t.site :=
  fun t _ => t.permitted strict

def tokens (strict : Bool) := ModuleDynamic.Goal.lex (.script strict)

theorem tokenized {strict source ts} (ok : tokens strict source = some ts) :
    Runtime.Lex.Scanned true true (bytes source) ts :=
  ModuleDynamic.Goal.scanned (g := .script strict) ok

theorem same_tokens (strict : Bool) (source : String) :
    tokens strict source = tokens false source := by
  cases strict with
  | false => rfl
  | true => exact Runtime.tokenize_strict source

end JsProof.Test262.DynamicSyntax
