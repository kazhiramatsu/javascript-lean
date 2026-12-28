import Test262ClassicForInEvalSequence
import Test262ForInGuardLex
import Test262CompletionsLex
import Test262ForOfSyntax

/-!
Each directly evaluated string is a complete, separately parsed Script. It permits the in operator even though a bare in-expression in the outer for initializer would be parsed differently. The outer statements cannot shadow eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForInEval
open JsProof.Test262.Runtime (Tokens)
open JsProof.Values (Text)
open AsyncFromSync (take textToken)
open GeneratorMeta (unpack)
open ForOf (smallNumber)

structure Program where
  elements : List Nat
  value : Nat
  queries : List Query
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

def prefixVars (ts : Tokens) : Option (List Nat × Nat × Tokens) := do
  let ts ← take [.word "var",.word "arr",.comma,.word "i",.semi,.word "arr",.eq,.lb] ts
  let (a,ts) ← smallNumber ts
  let (b,ts) ← smallNumber (← take [.comma] ts)
  let (c,ts) ← smallNumber (← take [.comma] ts)
  let (d,ts) ← smallNumber (← take [.comma] ts)
  let (e,ts) ← smallNumber (← take [.comma] ts)
  let (initial,ts) ← smallNumber (← take [.rb,.semi,.word "i",.eq] ts)
  pure ([a,b,c,d,e],initial,← take [.semi] ts)

def operand (ts : Tokens) : Option (Query × Tokens) := do
  match take [.word "i"] ts with
  | some rest => pure (.binding,rest)
  | none =>
    match take [.word "var",.word "i",.eq] ts with
    | some rest => do
      let (n,ts) ← smallNumber rest
      pure (.declare n,ts)
    | none => do
      let (n,ts) ← smallNumber ts
      pure (.literal n,ts)

def inner (ts : Tokens) : Option Query := do
  let (q,ts) ← operand ts
  let [] ← take [.word "in",.word "arr"] ts | none
  pure q

def capsule (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word "try",.lc,.word "for",.lp,.word "eval",.lp] ts
  let (code,ts) ← textToken ts
  let ts ← take [.rp,.semi,.number 1,.semi,.rp,.lc,.word "break",.semi,.rc,
    .semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let ts ← ForInGuard.testError [] ts
  pure (code,← take [.rc] ts)

def actions : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,t::ts => do
    let (code,rest) ← capsule (t::ts)
    let input ← Completions.nested code
    let q ← inner input
    pure (q :: (← actions fuel rest))

def parse (ts : Tokens) : Option Program := do
  let (xs,n,ts) ← prefixVars ts
  let q::qs ← actions 8 ts | none
  pure ⟨xs,n,q::qs⟩

inductive Decoded : Tokens → List Query → Prop
  | done : Decoded [] []
  | next : capsule ts = some (code,rest) →
      (ScopeEval.Inner.code code).map Char.toNat = code →
      Completions.Scanned false (ScopeEval.Inner.code code) input →
      inner input = some q → Decoded rest qs → Decoded ts (q :: qs)

theorem detailed {fuel ts qs} (parsed : actions fuel ts = some qs) : Decoded ts qs := by
  induction fuel generalizing ts qs with
  | zero =>
    cases ts with
    | nil => cases parsed;exact .done
    | cons => cases parsed
  | succ n ih =>
    cases ts with
    | nil => cases parsed;exact .done
    | cons t ts =>
      rw [actions] at parsed
      obtain ⟨⟨code,rest⟩,c,parsed⟩ := unpack parsed
      obtain ⟨_,scan,parsed⟩ := unpack parsed
      obtain ⟨_,q,parsed⟩ := unpack parsed
      obtain ⟨_,restOk,parsed⟩ := unpack parsed
      cases parsed
      have both := Completions.decoded scan
      exact .next c both.1 both.2 q (ih restOk)

def Source (ts : Tokens) (p : Program) :=
  ∃ rest, prefixVars ts = some (p.elements,p.value,rest) ∧
    p.queries ≠ [] ∧ Decoded rest p.queries

theorem complete {ts p} (ok : parse ts = some p) : Source ts p := by
  obtain ⟨⟨xs,n,rest⟩,pre,ok⟩ := unpack ok
  obtain ⟨qs,read,ok⟩ := unpack ok
  cases qs with
  | nil => cases ok
  | cons => cases ok;exact ⟨rest,pre,(fun h => nomatch h),detailed read⟩

end JsProof.Test262.ClassicForInEval
