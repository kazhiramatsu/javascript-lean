import Test262NumericSpacesLex

/-!
Read each call and bind every index and suffix from source. Only literal messages and the inert indexed throw formatter are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericSpaces
open JsProof.Values
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open BufferSlots.Read (take finish)

namespace Read

def index (name : String) : Words := [.word name,.lb,.word "index",.rb]

def failure : Tokens → Option Tokens
  | ⟨.lc,_⟩::⟨.word "throw",_⟩::⟨.word "new",false⟩::
    ⟨.word "Test262Error",_⟩::⟨.lp,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::ts => do
    let ts ← take (index "uspS" ++ [.plus]) ts
    let (_,ts) ← literal ts
    take [.rp,.semi,.rc] ts
  | _ => none

def leads (s : Words) : Words := s ++ [.plus]
def thrice (s : Words) := leads s ++ leads s ++ leads s

def check (op : Op) (args : Words) (ts : Tokens) : Option (Text × Tokens) := do
  let f := Lexeme.word op.name
  let head := if op = .integer then same else [.word "if",.lp]
  let ts ← take (head ++ [f,.lp] ++ args) ts
  let (tail,ts) ← literal ts
  let cmp := if op = .integer then Lexeme.comma else .word "!=="
  let ts ← take [.rp,cmp,f,.lp,.str tail,.rp] ts
  let ts ← match op with
    | .integer => BufferSlots.Read.finish ts
    | .floating => failure (← take [.rp] ts)
  return (tail,ts)

def last (op : Op) (ts : Tokens) : Option Tokens := do
  let head := if op = .integer then [Lexeme.word "let"] else []
  let ts ← take (head ++ [.word "n",.eq,.word op.name,.lp] ++ index "uspU" ++ [.rp,.semi]) ts
  match op with
  | .integer => BufferSlots.Read.finish (← take [.word "assert",.lp,.word "n",.word "!==",.word "n"] ts)
  | .floating =>
      failure (← take [.word "if",.lp,.bang,.lp,.word "n",.word "!==",.word "n",.rp,.rp] ts)

def units (op : Op) (ts : Tokens) : Option Program := do
  let (us,ts) ← table "uspU" ts
  let (labels,ts) ← table "uspS" ts
  let ts ← post (← take [.word "for",.lp,.word "var",.word "index",.eq,.number 0,.semi,
    .word "index",.word "<",.word "uspU",.dot,.word "length",.semi,.word "index"] ts)
  let (s,ts) ← check op (leads (index "uspU")) ts
  let (t,ts) ← check op (thrice (index "uspU")) ts
  guard (s = t)
  let [] ← take [.rc] (← last op ts) | none
  return .units op us labels t

def endSep (ts : Tokens) : Option Tokens := do
  BufferSlots.Read.finish (← take [.rp,.comma,.word "NaN"] ts)

def separator (op : Op) (u : Text) (ts : Tokens) : Option Program := do
  let sep := [Lexeme.word "mongolianVowelSeparator"]
  let beginCall := same ++ [.word op.name,.lp]
  let (t,ts) ← literal (← take (leads sep) ts)
  let ts ← endSep ts
  let ts ← endSep (← take (beginCall ++ thrice sep ++ [.str t]) ts)
  let [] ← endSep (← take (beginCall ++ sep) ts) | none
  return .separator op u t

def vowel (ts : Tokens) : Option Program := do
  let (u,ts) ← literal ts
  let ts ← take ([.semi] ++ same) ts
  match ts with
  | ⟨.word "parseInt",_⟩::⟨.lp,_⟩::ts => separator .integer u ts
  | ⟨.word "parseFloat",_⟩::⟨.lp,_⟩::ts => separator .floating u ts
  | _ => none

def radix (ts : Tokens) : Option Program := do
  let ts ← loop 36 ts
  let (s,ts) ← literal (← take (same ++ [.word "parseInt",.lp]) ts)
  let ts ← endSep (← take [.comma,.word "i"] ts)
  let [] ← take [.rc] ts | none
  return .radix s

end Read

def parse : Tokens → Option Program
  | ⟨.word "var",_⟩::⟨.word "n",_⟩::⟨.semi,_⟩::ts => Read.units .floating ts
  | ⟨.word "var",_⟩::⟨.word "mongolianVowelSeparator",_⟩::⟨.eq,_⟩::ts => Read.vowel ts
  | ts@(⟨.word "var",_⟩::_) => Read.units .integer ts
  | ts => Read.radix ts

end JsProof.Test262.NumericSpaces
