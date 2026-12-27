import ObjectStringPlus
import Test262StringCreation

/-! Left-associative + expressions starting with a text literal.
The expression language can reuse one previously computed string.
Empty object literals allocate at their position in the chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPlus
open Objects
open Objects.Strings
open Values (Datum Text)
open StringScripts (World)

inductive Term where
  | literal (d : Datum)
  | prior
  | ordinary
  deriving Lean.ToExpr

structure Expr where
  head : Text
  rest : List Term
  deriving Lean.ToExpr

def operand (h : World) (old : Option Text) : Term → Option (Objects.Value × World)
  | .literal d => some (.primitive d,h)
  | .prior => old.map fun s => (.primitive (.text s),h)
  | .ordinary => some (StringScripts.fresh h (StringScripts.proto 0))

theorem reference (ok : operand h old .prior = some (v,t)) :
    ∃ s, old = some s ∧ v = .primitive (.text s) ∧ t = h := by
  cases old with
  | none => cases ok
  | some s => cases ok; exact ⟨s,rfl,rfl,rfl⟩

def chain (old : Option Text) (h : World) (s : Text) : List Term → Option (Text × World)
  | [] => some (s,h)
  | x :: xs => do
    let (v,t) ← operand h old x
    let (other,u) ← Plus.add StringCalls.ops t s v
    chain old u other xs

inductive Linked (old : Option Text) : World → Text → List Term → Text → World → Prop where
  | done : Linked old h s [] s h
  | more : operand h old x = some (v,t) → Plus.Adds StringCalls.ops t s v next u →
      Linked old u next xs result w → Linked old h s (x :: xs) result w

theorem linked (ok : chain old h s xs = some (result,w)) :
    Linked old h s xs result w := by
  induction xs generalizing h s with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [chain] at ok
    obtain ⟨⟨v,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨other,u⟩,sum,last⟩ := Assign.bind_some_iff.mp rest
    exact .more got (Plus.add_iff.mp sum) (ih last)

def eval (h : World) (old : Option Text) (e : Expr) := chain old h e.head e.rest

namespace Parser
open TypedArrayBrands (Reader Tokens)

def term (saved : Option String) : Reader Term
  | .lc :: .rc :: xs => some (.ordinary,xs)
  | xs => do
    if let .word name :: ys := xs then
      if saved = some name then return (.prior,ys)
    let (d,tail) ← StringCreation.Parser.datum xs
    return (.literal d,tail)

def terms (saved : Option String) : Nat → Reader (List Term)
  | 0 => fun _ => none
  | n+1 => fun xs => do
    let .sign false :: rest := xs | return ([],xs)
    let (x,rest) ← term saved rest
    let (more,tail) ← terms saved n rest
    return (x :: more,tail)

def sum (saved : Option String) : Reader Expr
  | .text s :: xs => do
    let (rest,ys) ← terms saved (xs.length+1) xs
    return (⟨s,rest⟩,ys)
  | _ => none

end Parser
end JsProof.Test262.StringPlus
