import Test262SmGeneratorRowsData
import Test262AnnexConflictArgument
import Test262AsyncFromSyncSyntax

/-!
The inner loop is read again from the string obtained by exact UTF-16 concatenation. No earlier chunk is tokenized separately and no trailing token may remain. The catch branch is admitted only when the checked evaluation is normal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRows
open Objects
open Values (Text Number)
open GeneratorMeta (V num Store key)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)
def lex := AsyncFromSync.lexAll

structure Check where
  expected : Text
  suffix : Text
  deriving Repr, Lean.ToExpr

structure Program where
  bug : Nat
  summary : Text
  pairs : List Row
  triples : List Row
  a : Check
  b : Check
  c : Check
  d : Check
  chunks : List Text
  deriving Repr, Lean.ToExpr

def row (triple : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let (a,ts) ← numberToken (← take [.lb] ts)
  let (b,ts) ← numberToken (← take [.comma] ts)
  if triple then
    let (c,ts) ← numberToken (← take [.comma] ts)
    return (⟨a,b,some c⟩,← take [.rb] ts)
  pure (⟨a,b,none⟩,← take [.rb] ts)

def rows (triple : Bool) : Nat → Tokens → Option (List Row × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (r,ts) ← row triple ts
    if let some tail := take [.rb,.semi] ts then return ([r],tail)
    let (rs,ts) ← rows triple n (← take [.comma] ts)
    pure (r::rs,ts)

def loop (name : String) (triple : Bool) (ts : Tokens) : Option (Unit × Tokens) := do
  let ts ← take [.word "for",.lp,.word "var",.lb,.word "foo",.comma,.word "bar"] ts
  let ts ← take (if triple then [.comma,.word "baz"] else []) ts
  let ts ← take [.rb,.word "of",.word name,.rp,.lc,.word "actual",.addEq,.word "foo",
    .plus,.str [44],.plus,.word "bar"] ts
  let ts ← take (if triple then [.plus,.str [44],.plus,.word "baz"] else []) ts
  pure ((),← take [.plus,.str [59],.semi,.rc] ts)

def decoded (xs : List Text) := AnnexConflict.textArgument (loop "iter2" true) xs

def init (ts : Tokens) : Option (Text × Tokens) := do
  let (expected,ts) ← textToken (← take [.word "expect",.eq] ts)
  pure (expected,← take [.semi,.word "actual",.eq,.str [],.semi] ts)

def assertion (expected : Text) (ts : Tokens) : Option (Check × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "expect",.comma,
    .word "actual",.comma,.word "summary",.plus] ts
  let (suffix,ts) ← textToken ts
  pure (⟨expected,suffix⟩,← take [.rp,.semi] ts)

def check (name : String) (triple : Bool) (ts : Tokens) : Option (Check × Tokens) := do
  let (expected,ts) ← init ts
  let (_,ts) ← loop name triple ts
  assertion expected ts

def applyTo (iter list : String) :=
  take [.word "var",.word iter,.eq,.word "gen",.lp,.word list,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let (bug,ts) ← numberToken (← take [.word "var",.word "BUGNUMBER",.eq] ts)
  let (summary,ts) ← textToken (← take [.semi,.word "var",.word "summary",.eq] ts)
  let ts ← take [.semi,.word "var",.word "actual",.eq,.str [],.semi,
    .word "var",.word "expect",.eq,.str [],.semi,.word "test",.lp,.rp,.semi,
    .word "function",.word "test",.lp,.rp,.lc] ts
  let (pairs,ts) ← rows false 16 (← take [.word "var",.word "list1",.eq,.lb] ts)
  let (triples,ts) ← rows true 16 (← take [.word "var",.word "list2",.eq,.lb] ts)
  let (a,ts) ← check "list1" false ts
  let (b,ts) ← check "list2" true ts
  let ts ← take [.word "function",.star,.word "gen",.lp,.word "list",.rp,.lc,.word "for",
    .lp,.word "var",.word "test",.word "of",.word "list",.rp,.lc,.word "yield"] ts
  let ts ← take [.word "test",.semi,.rc,.rc] (← tight ts)
  let (c,ts) ← check "iter1" false (← applyTo "iter1" "list1" ts)
  let (expected,ts) ← init (← applyTo "iter2" "list2" ts)
  let (x,ts) ← textToken (← take [.word "try",.lc,.word "eval",.lp] ts)
  let (y,ts) ← textToken (← take [.plus] ts)
  let (z,ts) ← textToken (← take [.plus] ts)
  let ts ← take [.rp,.semi,.rc,.word "catch",.lp,.word "ex",.rp,.lc,
    .word "actual",.eq,.word "ex",.plus,.str [],.semi,.rc] ts
  let (d,ts) ← assertion expected ts
  let [] ← take [.rc] ts | none
  pure ⟨bug,summary,pairs,triples,a,b,c,d,[x,y,z]⟩

end JsProof.Test262.SmGeneratorRows
