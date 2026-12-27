import Test262ForOfScopeProgram

/-!
Read closed typed observations for head TDZ and per-iteration
closure capture. Preserve return line breaks and exact source messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)

def atom : Reader Atom
  | ⟨.word "NaN",_⟩ :: ts => some (.primitive (.number .nan),ts)
  | ts => do
    let (v,ts) ← Completions.literal ts
    pure (.primitive v.datum,ts)

def declaration : Reader Bool
  | ⟨.word "const",_⟩ :: ts => some (true,ts)
  | ⟨.word "let",_⟩ :: ts => some (false,ts)
  | _ => none

def assignAtom (lhs : List Lexeme) (ts : Tokens) : Option (Atom × Tokens) := do
  let (v,ts) ← atom (← take (lhs ++ [.eq]) ts)
  pure (v,← semi ts)

/-- A line break after return would change the observation. -/
def closure (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.word "x",.semi,.rc] (← tight ts)

def typeofClosure :=
  take [.word "function",.lp,.rp,.lc,.word "typeof",.word "x",.semi,.rc]

def sameValue (lhs : List Lexeme) (message : Option String) (ts : Tokens) :
    Option (Answer × Tokens) := do
  let (v,ts) ← atom (← take (Completions.same ++ lhs ++ [.comma]) ts)
  let more := match message with
    | none => []
    | some m => [Lexeme.comma,.str (ascii m)]
  pure (.normal v,← take (more ++ [.rp,.semi]) ts)

def throws : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma]

def readTdz (ts : Tokens) : Option Program := do
  let ts ← take (throws ++ [.word "function",.lp,.rp,.lc]) ts
  let (v,ts) ← assignAtom [.word "let",.word "x"] ts
  let (immutable,ts) ← declaration (← take [.word "for",.lp] ts)
  let [] ← take [.word "x",.word "of",.lb,.word "x",.rb,.rp,.lc,.rc,.rc,.rp,.semi] ts | none
  pure (.compare (.tdz immutable v) [.referenceError])

def readPair (ts : Tokens) : Option (Atom × Atom × Tokens) := do
  let (a,ts) ← atom (← take [.lb] ts)
  let (b,ts) ← atom (← take [.comma] ts)
  pure (a,b,← take [.rb] ts)

def readBoundary (ts : Tokens) : Option Program := do
  let (v,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take [.word "var",.word "probeFirst",.comma,.word "probeSecond",.semi,
    .word "for",.lp,.word "let",.word "x",.word "of"] ts
  let (a,b,ts) ← readPair ts
  let ts ← take [.rp,.word "if",.lp,.bang,.word "probeFirst",.rp,.word "probeFirst",.eq] ts
  let ts ← take [.semi,.word "else",.word "probeSecond",.eq] (← closure ts)
  let (x,ts) ← sameValue [.word "probeFirst",.lp,.rp] none (← semi (← closure ts))
  let (y,[]) ← sameValue [.word "probeSecond",.lp,.rp] none ts | none
  pure (.compare (.boundary v a b) [x,y])

def indexed (i : Nat) := [Lexeme.word "f",.lb,.number i,.rb,.lp,.rp]

def readSum (ts : Tokens) : Option Program := do
  let ts ← take [.word "let",.word "s",.eq,.number 0,.semi,.word "let",.word "f",.eq,
    .lb,.word "undefined",.comma,.word "undefined",.comma,.word "undefined",.rb,.semi,
    .word "for",.lp] ts
  let (imm,ts) ← declaration ts
  let (a,ts) ← smallNumber (← take [.word "x",.word "of",.lb] ts)
  let (b,ts) ← smallNumber (← take [.comma] ts)
  let (c,ts) ← smallNumber (← take [.comma] ts)
  let ts ← take [.rb,.rp,.lc,.word "s",.addEq,.word "x",.semi,.word "f",.lb,
    .word "x",.minus,.number 1,.rb,.eq] ts
  let ts ← take [.rc] (← closure ts)
  let (s,ts) ← sameValue [.word "s"] (some "The value of `s` is `6`") ts
  let (x,ts) ← sameValue (indexed 0) (some "`f[0]()` returns `1`") ts
  let (y,ts) ← sameValue (indexed 1) (some "`f[1]()` returns `2`") ts
  let (z,[]) ← sameValue (indexed 2) (some "`f[2]()` returns `3`") ts | none
  pure (.compare (.counter imm a b c) [s,x,y,z])

end JsProof.Test262.ForOf.Lexical
