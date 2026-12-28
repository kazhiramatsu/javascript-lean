import Test262ForInEvalProgram
import Test262ForInEvalChecks

/-!
The inner eval argument is decoded from the real string literal
using the existing ASCII nested-script scanner. Require either a var
declaration in that script or one in the outer list, in each case with
the same holder and index names in the assignment expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)
open JsProof.Values (Text)

def digitValue (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← AsyncFromSync.numberToken ts
  guard (1 ≤ n && n ≤ 4)
  pure (n,ts)

def arrayLiteral (ts : Tokens) : Option (Literal × Tokens) := do
  let (a,ts) ← digitValue (← take [.lb] ts)
  let (b,ts) ← digitValue (← take [.comma] ts)
  let (c,ts) ← digitValue (← take [.comma] ts)
  let (d,ts) ← digitValue (← take [.comma] ts)
  pure (.array a b c d,← take [.rb] ts)

def dictionary (ts : Tokens) : Option (Literal × Tokens) := do
  let (a,ts) ← textToken (← take [.lc,.number 2,.colon] ts)
  let (b,ts) ← textToken (← take [.comma,.number 1,.colon] ts)
  let (c,ts) ← textToken (← take [.comma,.number 4,.colon] ts)
  let (d,ts) ← textToken (← take [.comma,.number 3,.colon] ts)
  pure (.object a b c d,← take [.rc] ts)

def inner (declares array : Bool) (ts : Tokens) : Option Literal := do
  let holderName := if array then Lexeme.word "arr" else Lexeme.word "hash"
  let ts ← take [.word "for",.lp] ts
  let ts ← if declares then take [.word "var"] ts else pure ts
  let ts ← take [.word "ind",.word "in",.lp,holderName,.eq] ts
  let (data,ts) ← if array then arrayLiteral ts else dictionary ts
  let [] ← take [.rp,.rp,.word "__str",.addEq,holderName,.lb,.word "ind",.rb] ts | none
  pure data

structure Header where
  declares : Bool
  array : Bool
  code : Text
  rest : Tokens

def preamble (ts : Tokens) : Option Header := do
  let ts ← take [.word "var",.word "__str",.comma,.word "__evaluated",.comma] ts
  let (array,ts) ← match ts with
    | ⟨.word "arr",_⟩ :: tail => some (true,tail)
    | ⟨.word "hash",_⟩ :: tail => some (false,tail)
    | _ => none
  let (declares,ts) ← match take [.comma,.word "ind"] ts with
    | some more => some (false,more)
    | none => some (true,ts)
  let ts ← take [.semi,.word "__str",.eq,.str [],.semi,.word "__evaluated",
    .eq,.word "eval",.lp] ts
  let (code,ts) ← textToken ts
  pure ⟨declares,array,code,← take [.rp,.semi] ts⟩

def parse (ts : Tokens) : Option Program := do
  let h ← preamble ts
  let input ← Completions.nested h.code
  let data ← inner h.declares h.array input
  let qs ← observations h.array h.rest
  pure ⟨h.declares,data,qs⟩

def Decoded (ts : Tokens) (p : Program) : Prop :=
  ∃ h inside, preamble ts = some h ∧ p.declares = h.declares ∧
    (ScopeEval.Inner.code h.code).map Char.toNat = h.code ∧
    Completions.Scanned false (ScopeEval.Inner.code h.code) inside ∧
    inner h.declares h.array inside = some p.rhs ∧ observations h.array h.rest = some p.queries

theorem decoded {ts p} (ok : parse ts = some p) : Decoded ts p := by
  obtain ⟨h,head,ok⟩ := Objects.ForIn.unpack ok
  obtain ⟨input,lexed,ok⟩ := Objects.ForIn.unpack ok
  obtain ⟨rhs,parsed,ok⟩ := Objects.ForIn.unpack ok
  obtain ⟨qs,checked,ok⟩ := Objects.ForIn.unpack ok
  cases ok
  have both := Completions.decoded lexed
  exact ⟨h,input,head,rfl,both.1,both.2,parsed,checked⟩

end JsProof.Test262.ForInEval
