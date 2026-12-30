import Test262ClassInnerNameEnv
import Test262AsyncFromSyncSyntax

/-!
One grammar for declarations and named expressions. Check all four member kinds and the assignment, assertion and access order. Getter and setter syntax have different argument counts. The denial grammar requires both local class forms at every site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken finish)

abbrev lex := AsyncFromSync.lexAll

inductive Program where
  | positive (form : Form)
  | denial
  deriving Repr, Lean.ToExpr, DecidableEq

def check (left right : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word left,.comma,.word right,.comma] ts
  let (_,ts) ← textToken ts
  take [.rp,.semi] ts

def head : Site → List Lexeme
  | .ctor => [.word "constructor",.lp,.rp,.lc]
  | .method => [.word "m",.lp,.rp,.lc]
  | .getter => [.word "get",.word "x",.lp,.rp,.lc]
  | .setter => [.word "set",.word "x",.lp,.word "_",.rp,.lc]

def suffix (v : Nat) : Site → List Lexeme
  | .ctor => []
  | .method => [.dot,.word "m",.lp,.rp]
  | .getter => [.dot,.word "x"]
  | .setter => [.dot,.word "x",.eq,.number v]

def members (f : Form) : List Site → Tokens → Option Tokens
  | [],ts => take [.rc] ts
  | s::rest,ts => do
    let ts ← take (head s) ts
    let ts ← match f with
      | .expression => check "C" "Cv" ts
      | .declaration => some ts
    let ts ← take [.word (f.slot s),.eq,.word "C",.semi,.rc] ts
    members f rest ts

def actions (f : Form) : List Site → Tokens → Option Tokens
  | [],ts => some ts
  | s::rest,ts => do
    let ts ← match f,s with
      | .declaration,.ctor | .expression,_ => some ts
      | .declaration,_ => take [.word "C2",.eq,.word "undefined",.semi] ts
    let ts ← take ([.word "new",.word f.outer,.lp,.rp] ++ suffix 1 s ++ [.semi]) ts
    let ts ← match f with
      | .declaration => check "C" "C2" ts
      | .expression => check s.slot "Cv" ts
    actions f rest ts

def prefixCode : Form → List Lexeme
  | .declaration => [.word "var",.word "C2",.semi]
  | .expression =>
    [.word "var",.word "Cc",.semi,.word "var",.word "Cm",.semi,.word "var",.word "Cgx",
      .semi,.word "var",.word "Csx",.semi,.word "var",.word "Cv",.eq]

def positive (f : Form) (ts : Tokens) : Option Program := do
  let ts ← take (prefixCode f ++ [.word "class",.word "C",.lc]) ts
  let ts ← members f sites ts
  let ts ← match f with
    | .declaration => some ts
    | .expression => take [.semi] ts
  let [] ← actions f sites ts | none
  pure (.positive f)

def rejected (f : Form) (s : Site) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let ts ← match f,s with
    | .declaration,_ => some ts
    | .expression,.ctor | .expression,.method => take [.word "new",.lp] ts
    | .expression,_ => take [.lp,.word "new",.lp] ts
  let ts ← take ([.word "class",.word "C",.lc] ++ head s ++
    [.word "C",.eq,.number 42,.semi,.rc,.rc]) ts
  let ts ← match f,s with
    | .declaration,_ => take [.semi,.word "new",.word "C",.lp,.rp] ts
    | .expression,.ctor | .expression,.method => take [.rp] ts
    | .expression,_ => take [.rp,.rp] ts
  let ts ← finish (← take (suffix 15 s) ts)
  take [.rc,.rp,.semi] ts

def both : List Site → Tokens → Option Tokens
  | [],ts => some ts
  | s::rest,ts => do
    let ts ← rejected .declaration s ts
    both rest (← rejected .expression s ts)

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "C2",_⟩::_) => positive .declaration ts
  | ts@(⟨.word "var",_⟩::_) => positive .expression ts
  | ts => do
    let [] ← both sites ts | none
    pure .denial

end JsProof.Test262.ClassInnerName
