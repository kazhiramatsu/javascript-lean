import TestNegativeNames
import Test262AsyncFromSyncSyntax
import Test262ScopeEvalInstantiation
import Test262LetLineRule

/-!
Use the same normalized identifier scanner as the early-error checker. The suffix after the maximal IdentifierName must be exactly a colon and a numeric expression statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelValue
open Negative
open GeneratorMeta (unpack repack)
open AsyncFromSync (take numberToken)

structure Tokens where
  label : String
  escaped : Bool
  body : Runtime.Tokens
  deriving Lean.ToExpr

def decode (c : Char) (cs : List Char) : Option Tokens := do
  let (word,tail) ← Names.readName c cs
  let ts ← Runtime.Lex.scan false (tail.rest.length+1) false tail.rest
  pure ⟨word.text,word.escaped,ts⟩

def lex (src : String) : JsProof.Result Tokens :=
  match Negative.Header.trim (bytes src) with
  | [] => JsProof.reject "labelValue" "missing label"
  | c::cs =>
    match decode c cs with
    | some ts => .ok ts
    | none => JsProof.reject "labelValue" "unsupported label"

theorem scanned {src ts} (ok : lex src = .ok ts) :
    ∃ c cs tail, Negative.Header.trim (bytes src) = c::cs ∧
      Names.readName c cs = some (⟨ts.label,ts.escaped⟩,tail) ∧
      Runtime.Lex.Scanned false false tail.rest ts.body := by
  unfold lex at ok
  cases eq : Negative.Header.trim (bytes src) with
  | nil => rw [eq] at ok;cases ok
  | cons c cs =>
    rw [eq] at ok
    dsimp only at ok
    cases hit : decode c cs with
    | none => rw [hit] at ok;cases ok
    | some a =>
      rw [hit] at ok
      cases ok
      obtain ⟨⟨⟨_,_⟩,tail⟩,word,more⟩ := unpack hit
      obtain ⟨_,rest,eq'⟩ := unpack more
      cases eq'
      exact ⟨_,_,tail,rfl,word,Runtime.Lex.scan_sound rest⟩

structure Program where
  name : String
  escaped : Bool
  value : Nat
  deriving Lean.ToExpr

def parse (wanted : String) (ts : Tokens) : Option Program := do
  guard (ts.label = wanted)
  let (n,t) ← numberToken (← take [.colon] ts.body)
  let [] ← take [.semi] t | none
  pure ⟨ts.label,ts.escaped,n⟩

theorem named {wanted ts p} (hit : parse wanted ts = some p) :
    p.name = wanted ∧ p.name = ts.label ∧ p.escaped = ts.escaped := by
  obtain ⟨_,ok,hit⟩ := unpack hit
  obtain ⟨_,_,hit⟩ := unpack hit
  obtain ⟨⟨_,_⟩,_,hit⟩ := unpack hit
  obtain ⟨tail,_,done⟩ := unpack hit
  cases tail <;> cases done
  exact ⟨ScopeEval.allowed ok,rfl,rfl⟩

end JsProof.Test262.LabelValue
