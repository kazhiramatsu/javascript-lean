import Test262ClassicForContinueCheck
import Test262ClassicForLabelRead

/-!
Recognize one admitted loop and preserve every restricted line boundary in return, continue and postfix increment. The modulo token is disjoint from compound assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take tight textToken numberToken)
open GeneratorMeta (ascii)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '%','='::_ => none
  | '%',cs => some (.symbol (.word "%"),cs)
  | c,cs => ClassicForLabel.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "classicForContinue" "unsupported token in loop"

def binding (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "for",.lp,.word "let",.word name,.eq,.number 0,.semi,
    .word name,.word "<"] ts
  let (n,ts) ← numberToken ts
  guard (n ≤ 8)
  pure (n,← take [.semi] ts)

def bump (name : String) (ts : Tokens) : Option Tokens := do
  take [.increment] (← tight (← take [.word name] ts))

def headed (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← binding name ts
  pure (n,← take [.rp,.lc] (← bump name ts))

def pushCode (expr : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "probes",.dot,.word "push",.lp,.word "function",.lp,.rp,
    .lc,.word "return"] ts
  take (expr ++ [.semi,.rc,.rp,.semi]) (← tight ts)

def saveCode := pushCode [.word "i"]
def markCode := pushCode [.str (ascii "f"),.plus,.word "i"]
def pairCode := pushCode [.word "i",.plus,.str (ascii ":"),.plus,.word "j"]

def resume (label : Option String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "continue"] ts
  match label with
  | none => take [.semi] ts
  | some name => do take [.word name,.semi] (← tight ts)

def oddCode (ts : Tokens) : Option Tokens := do
  resume none (← take [.word "if",.lp,.word "i",.word "%",.number 2,.rp] ts)

def conditional (ts : Tokens) : Option (Mode × Tokens) := do
  pure (.conditional,← oddCode (← saveCode ts))

def filtered (ts : Tokens) : Option (Mode × Tokens) := do
  pure (.filtered,← saveCode (← oddCode ts))

def ordinary (ts : Tokens) : Option (Mode × Tokens) := do
  pure (.ordinary,← resume none (← saveCode ts))

def cleanup (ts : Tokens) : Option (Mode × Tokens) := do
  let ts ← resume none (← saveCode (← take [.word "try",.lc] ts))
  let ts ← markCode (← take [.rc,.word "finally",.lc] ts)
  pure (.cleanup,← take [.rc] ts)

def ordinaryHead (ts : Tokens) : Option (Mode × Nat × Tokens) := do
  let (n,ts) ← headed "i" ts
  let (mode,ts) ← ordinary ts <|> conditional ts <|> filtered ts <|> cleanup ts
  pure (mode,n,← take [.rc] ts)

def bodyHead (ts : Tokens) : Option (Mode × Nat × Tokens) := do
  let (n,ts) ← binding "i" ts
  let ts ← bump "i" (← saveCode (← take [.rp,.lc] ts))
  let ts ← resume none (← take [.semi] ts)
  pure (.bodyUpdate,n,← take [.rc] ts)

def labelled (ts : Tokens) : Option (Mode × Nat × Tokens) := do
  let (n,ts) ← headed "i" (← take [.word "label",.colon] ts)
  let ts ← resume (some "label") (← saveCode ts)
  pure (.labelled,n,← take [.rc] ts)

def pairHead (ts : Tokens) : Option (Mode × Nat × Tokens) := do
  let (n,ts) ← headed "i" (← take [.word "outer",.colon] ts)
  let (m,ts) ← headed "j" ts
  let ts ← resume (some "outer") (← take [.word "if",.lp,.word "j",.word ">",.word "i",.rp] ts)
  pure (.nested m,n,← take [.rc,.rc] (← pairCode ts))

end JsProof.Test262.ClassicForContinue
