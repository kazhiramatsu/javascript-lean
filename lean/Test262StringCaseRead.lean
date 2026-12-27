import ObjectStringCaseLaws
import Test262StringGuardRealm
import Test262StringLiteralScan

/-! The receiver, expected value and optional diagnostic are String
literals. No assertion can change the prototype or access user code.
The reader consumes every statement including its explicit semicolon. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCase
open Objects Objects.Strings
open Casing (Direction)
open Values (Text)

structure Action where
  direction : Direction
  subject : Text
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Action
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

def direction : String → Option Direction
  | "toLowerCase" => some .lower
  | "toUpperCase" => some .upper
  | _ => none

def close : Tokens → Option Tokens
  | .rp :: .semi :: rest => some rest
  | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def assertion : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .text x :: .dot :: .word name :: .lp :: .rp :: .comma :: .text z :: xs => do
    return (⟨← direction name,x,z⟩,← close xs)
  | _ => none

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,xs => do
    let (item,rest) ← assertion xs
    return item :: (← read n rest)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read ts.length (ts.map (·.kind))

def method : Direction → StringGuard.Method
  | .lower => .lower
  | .upper => .upper

def Action.check (a : Action) := Casing.check a.direction a.subject a.expected

def Action.Valid (a : Action) : Prop :=
  StringGuard.Listed (method a.direction) ∧
  Casing.Direct a.direction a.subject a.expected

theorem Action.check_iff {a : Action} : a.check = true ↔ a.Valid :=
  ⟨fun ok => ⟨StringGuard.listed _,Casing.check_iff.mp ok⟩,
   fun ok => Casing.check_iff.mpr ok.2⟩

theorem Action.Valid.runs {S : Type} {a : Action} (ok : a.Valid) (ops : Ops S) (h : Heap S) :
    Casing.run a.direction ops h (.primitive (.text a.subject)) = some (.ok a.expected,h) :=
  ok.2.runs ops h

def check : Program → Bool
  | [] => false
  | a :: p => a.check && p.all Action.check

inductive Chain : Program → Prop
  | nil : Chain []
  | cons : a.Valid → Chain rest → Chain (a :: rest)

theorem Chain.append {p q : Program} (x : Chain p) (y : Chain q) : Chain (p ++ q) := by
  induction x with
  | nil => exact y
  | cons ok _ ih => exact .cons ok ih

theorem Chain.runs {p : Program} {a : Action} (x : Chain p) (member : a ∈ p)
    {S : Type} (ops : Ops S) (h : Heap S) :
    Casing.run a.direction ops h (.primitive (.text a.subject)) = some (.ok a.expected,h) := by
  induction x with
  | nil => cases member
  | cons ok _ ih =>
    cases member with
    | head => exact ok.runs ops h
    | tail _ mem => exact ih mem

def Verified (p : Program) : Prop := p ≠ [] ∧ Chain p

theorem chain {p : Program} (ok : p.all Action.check = true) : Chain p := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (Action.check_iff.mp ok.1) (ih ok.2)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases p with
  | nil => cases ok
  | cons a p =>
    exact ⟨(by intro eq; cases eq), chain (by rw [List.all_cons];exact ok)⟩

end JsProof.Test262.StringCase
