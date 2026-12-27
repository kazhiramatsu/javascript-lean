import Test262BinaryOperands

/-!
Precedence climbing with two bounds. The nesting budget follows
subexpressions, and the chain budget counts the remaining operators.
Stopping before an unconsumed operator requires a lower precedence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

open JsProof.Test262.Runtime (Lexeme)

namespace Read

def next (minPower : Nat) : Tokens → Option (Operator × Tokens)
  | [] => none
  | ⟨token,_⟩ :: tail => do
    let op ← binary token
    guard (minPower ≤ op.power)
    return (op,tail)

variable (recur : Nat → Reader Expr) (minPower : Nat)

def climb : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | fuel+1,left,tokens =>
    match next minPower tokens with
    | none => some (left,tokens)
    | some (op,t) => do
      let (right,t) ← recur op.right t
      let value ← op.build left right
      climb fuel value t

inductive Chain : Expr → Tokens → Expr → Tokens → Prop where
  | done : next minPower ts = none → Chain left ts left ts
  | more : next minPower ts = some (op,t) →
      recur op.right t = some (right,u) → op.build left right = some value →
      Chain value u answer rest → Chain left ts answer rest

variable {recur minPower} {left answer : Expr} {ts rest : Tokens}

theorem climbed (ok : climb recur minPower fuel left ts = some (answer,rest)) :
    Chain recur minPower left ts answer rest := by
  induction fuel generalizing left ts with
  | zero => cases ok
  | succ fuel ih =>
    rw [climb] at ok
    cases h : next minPower ts with
    | none => rw [h] at ok; cases ok; exact .done h
    | some q =>
      obtain ⟨op,t⟩ := q
      rw [h] at ok
      dsimp only at ok
      cases recursed : recur op.right t with
      | none => rw [recursed] at ok; cases ok
      | some p =>
        obtain ⟨right,u⟩ := p
        rw [recursed] at ok
        change (do let value ← op.build left right; climb recur minPower fuel value u) = _ at ok
        cases built : op.build left right with
        | none => rw [built] at ok; cases ok
        | some value =>
          rw [built] at ok
          exact .more h recursed built (ih ok)

theorem Chain.stopped (h : Chain recur minPower left ts answer rest) :
    next minPower rest = none := by
  induction h with
  | done e => exact e
  | more _ _ _ _ ih => exact ih

theorem Chain.unique (h : Chain recur minPower left ts answer rest)
    (other : Chain recur minPower left ts x ys) : answer = x ∧ rest = ys := by
  induction h with
  | done done =>
    cases other with
    | done => exact ⟨rfl,rfl⟩
    | more h => rw [done] at h; cases h
  | more n r build _ ih =>
    cases other with
    | done h => rw [n] at h; cases h
    | more n' r' build' later =>
      rw [n] at n'
      cases n'
      rw [r] at r'
      cases r'
      rw [build] at build'
      cases build'
      exact ih later

def expression (strict : Bool) : Nat → Nat → Reader Expr
  | 0,_,_ => none
  | fuel+1,minimum,tokens => do
    let recurse := expression strict fuel
    let (first,t) ← atom strict recurse tokens
    climb recurse minimum (t.length+1) first t

theorem ended (ok : expression strict fuel minPower ts = some (answer,rest)) :
    next minPower rest = none := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    rw [expression] at ok
    dsimp only at ok
    cases first : atom strict (expression strict fuel) ts with
    | none => rw [first] at ok; cases ok
    | some p =>
      obtain ⟨a,t⟩ := p
      rw [first] at ok
      exact (climbed (fuel := t.length+1) (ts := t) (left := a)
        (recur := expression strict fuel) (minPower := minPower) ok).stopped

def expr (strict : Bool) (minPower : Nat) (ts : Tokens) :=
  expression strict 96 minPower ts

theorem no_leftover (ok : expr strict 1 ts = some (answer, ⟨op,line⟩ :: more))
    (known : binary op = some b) (pos : 1 ≤ b.power) : False := by
  have stop := ended ok
  rw [next,known] at stop
  change (do guard (1 ≤ b.power); some (b,more)) = none at stop
  simp only [guard,ite_eq_left pos] at stop
  cases stop

end Read

end JsProof.Test262.BinaryScript
