import Test262ClassicForEmptyScope
import Test262CompletionsLex
import Test262ForOfSyntax

/-!
A closed Script or a direct eval with its own complete token stream. An explicit semicolon or a line break precedes the next var declaration. A postfix operator must be on the same line as its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForEmpty
open JsProof.Test262.Runtime (Tokens)
open JsProof.Values (Text)
open AsyncFromSync (take tight textToken)
open ForOf (smallNumber Scalar)
open GeneratorMeta (unpack)

def lex := AsyncFromSync.lexAll

def endInit (ts : Tokens) : Option Tokens := do
  match take [.semi] ts with
  | some more => pure more
  | none => do
    let next :: _ := ts | none
    guard next.line
    pure ts

def setLimit (ts : Tokens) : Option (Nat × Tokens) := do
  let (limit,ts) ← smallNumber (← take [.word "var",.word "supreme",.eq] ts)
  pure (limit,← endInit ts)

def clauses (declares : Bool) (ts : Tokens) : Option Unit := do
  let ts ← take [.word "for",.lp] ts
  let ts ← if declares then take [.word "var"] ts else some ts
  let ts ← take [.word "count",.eq,.number 0,.semi,.semi,.rp,.lc,
    .word "if",.lp,.word "count",.same,.word "supreme",.rp,.word "break",.semi,
    .word "else",.word "count"] ts
  let [] ← take [.increment,.semi,.rc] (← tight ts) | none
  pure ()

def direct (ts : Tokens) : Option Program := do
  let (limit,ts) ← setLimit ts
  let (declares,ts) := match take [.word "var",.word "count",.semi] ts with
    | some rest => (false,rest)
    | none => (true,ts)
  clauses declares ts
  pure ⟨declares,limit,.undef⟩

def separate (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "var",.word "supreme",.comma,.word "count",.semi,
    .word "supreme",.eq] ts
  let (limit,ts) ← smallNumber ts
  pure (limit,← endInit ts)

def expected (ts : Tokens) : Option (Scalar × Tokens) := do
  match take [.word "void",.number 0] ts with
  | some rest => pure (.undef,rest)
  | none => do
    let (n,ts) ← smallNumber ts
    pure (.num n,ts)

def capsule (ts : Tokens) : Option (Program × Text) := do
  let (declares,limit,ts) ← match separate ts with
    | some rest => some (false,rest)
    | none => do pure (true,← setLimit ts)
  let (code,ts) ← textToken (← take [.word "var",.word "__evaluated",.eq,
    .word "eval",.lp] ts)
  let ts ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "__evaluated",.comma] ts
  let (wanted,ts) ← expected ts
  let (_,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.plus,.word "__evaluated",.rp,.semi] ts | none
  pure (⟨declares,limit,wanted⟩,code)

def nested (ts : Tokens) : Option Program := do
  let (p,code) ← capsule ts
  let input ← Completions.nested code
  clauses p.declares input
  pure p

def read : Context → Tokens → Option Program
  | .direct => direct
  | .nested => nested

def Decoded (ts : Tokens) (p : Program) : Prop :=
  ∃ code inside, capsule ts = some (p,code) ∧
    (ScopeEval.Inner.code code).map Char.toNat = code ∧
    Completions.Scanned false (ScopeEval.Inner.code code) inside ∧
    clauses p.declares inside = some ()

theorem decoded {ts p} (ok : nested ts = some p) : Decoded ts p := by
  obtain ⟨⟨_,code⟩,outer,ok⟩ := unpack ok
  obtain ⟨input,lexed,ok⟩ := unpack ok
  obtain ⟨⟨⟩,inner,ok⟩ := unpack ok
  cases ok
  have both := Completions.decoded lexed
  exact ⟨code,input,outer,both.1,both.2,inner⟩

end JsProof.Test262.ClassicForEmpty
