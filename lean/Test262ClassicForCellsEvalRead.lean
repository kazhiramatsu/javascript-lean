import Test262ClassicForCellsEvalObserve
import Test262ClassicForCellsRead
import Test262CompletionsLex

/-!
Parse each declaration inside the actual eval string and require end-of-input. Assertion argument order, index and position are read from executable expressions. Diagnostic strings for indexed assertions are inert literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCellsEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open AsyncFromSync (take tight textToken)
open ForOf (smallNumber semi)
open ForOf.Lexical (Answer atom sameValue)
open ClassicForCells (vars runFlag testCapture trailing)
open GeneratorMeta (unpack)

def lex := AsyncFromSync.lexAll

def assignment (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← smallNumber (← take [.word "var",.word name,.eq] ts)
  pure (n,← semi ts)

def direct (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (code,ts) ← textToken (← take [.word "eval",.lp] ts)
  let input ← Completions.nested code
  let (n,[]) ← assignment name input | none
  pure (n,← take [.rp] ts)

theorem complete {name ts n rest} (parsed : direct name ts = some (n,rest)) :
    ∃ code input tail, (ScopeEval.Inner.code code).map Char.toNat = code ∧
      Completions.Scanned false (ScopeEval.Inner.code code) input ∧
      (take [.word "eval",.lp] ts >>= textToken) = some (code,tail) ∧
      assignment name input = some (n,[]) ∧ take [.rp] tail = some rest := by
  obtain ⟨_,start,parsed⟩ := unpack parsed
  obtain ⟨⟨code,tail⟩,arg,parsed⟩ := unpack parsed
  obtain ⟨input,scan,parsed⟩ := unpack parsed
  obtain ⟨⟨_,unused⟩,read,parsed⟩ := unpack parsed
  cases unused with
  | cons => cases parsed
  | nil =>
    obtain ⟨_,close,parsed⟩ := unpack parsed
    cases parsed
    have both := Completions.decoded scan
    exact ⟨code,input,tail,both.1,both.2,by rw [start];exact arg,read,close⟩

def function (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name,.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.lb,.word "x",.comma,.word "y",.comma,.word "z",.rb,.semi,.rc] (← tight ts)

def probe (name : String) (msg : String) :=
  sameValue [.word ("probe" ++ name),.lp,.rp] (some msg)

def scalarChecks (ts : Tokens) : Option (List Answer) := do
  let (a,ts) ← probe "Before" "reference preceding statement" ts
  let (b,ts) ← ClassicForCells.testProbe ts
  let (c,ts) ← ClassicForCells.bodyProbe ts
  let (d,ts) ← ClassicForCells.incrProbe ts
  let (e,[]) ← sameValue [.word "x"] (some "reference following statement") ts | none
  pure [a,b,c,d,e]

def vectorCheck (name : String) (i : Nat) (ts : Tokens) : Option (Answer × Tokens) := do
  let (v,ts) ← atom (← take (Completions.same ++ [.word ("probe" ++ name),.lp,
    .rp,.lb,.number i,.rb,.comma]) ts)
  let (_,ts) ← textToken (← take [.comma] ts)
  pure (.normal v,← take [.rp,.semi] ts)

def row (name : String) (ts : Tokens) : Option (List Answer × Tokens) := do
  let (a,ts) ← vectorCheck name 0 ts
  let (b,ts) ← vectorCheck name 1 ts
  let (c,ts) ← vectorCheck name 2 ts
  pure ([a,b,c],ts)

def vectorChecks (ts : Tokens) : Option (List Answer) := do
  let (a,ts) ← row "Before" ts
  let (b,ts) ← row "Test" ts
  let (c,ts) ← row "Body" ts
  let (d,[]) ← row "Incr" ts | none
  pure (a ++ b ++ c ++ d)

def head (ts : Tokens) : Option Program := do
  let ts ← vars [] (← ForOf.Lexical.before ts)
  let ts ← take [.word "for",.lp,.word "var",.word "_",.eq] (← runFlag ts)
  let (x,ts) ← direct "x" ts
  let ts ← trailing (← testCapture (← ClassicForCells.guarded ts))
  let (last,ts) ← assignment "x" ts
  pure ⟨.head x,{x := .num last},← scalarChecks ts⟩

def vector (ts : Tokens) : Option Program := do
  let ts ← function "probeBefore" (← take [.word "var"] ts)
  let ts ← runFlag (← vars [] (← semi ts))
  let (x,ts) ← direct "x" (← take [.word "for",.lp,.semi,.word "run",.both,.lp] ts)
  let ts ← function "probeTest" (← take [.comma] ts)
  let (y,ts) ← direct "y" (← take [.rp,.semi] ts)
  let ts ← function "probeIncr" (← take [.comma] ts)
  let (z,ts) ← smallNumber (← take [.rp,.word "var",.word "z",.eq] ts)
  let ts ← function "probeBody" (← take [.comma,.word "_",.eq,.lp] ts)
  let ts ← take [.rp,.comma,.word "run",.eq,.word "false",.semi] ts
  let (a,ts) ← assignment "x" ts
  let (b,ts) ← assignment "y" ts
  let (c,ts) ← assignment "z" ts
  pure ⟨.body x y z,⟨.num a,.num b,.num c⟩,← vectorChecks ts⟩

def parse (ts : Tokens) : Option Program := head ts <|> vector ts

end JsProof.Test262.ClassicForCellsEval
