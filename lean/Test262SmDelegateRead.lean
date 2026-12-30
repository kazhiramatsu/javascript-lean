import Test262SmDelegateRun
import Test262HarnessSelfAtom

/-!
Extend Runtime.Lex only for the operators used by these generator expressions. A special marker cannot be injected with an IdentifierName.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open AsyncFromSync (booleanToken finish optionalComma)

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'-'::'-'::cs => do
    guard (!cs.head?.any (· == '>'))
    pure (⟨.word "#dec",line⟩ :: (← scan n false cs))
  | n+1,line,'='::'='::cs => do
    guard (!cs.head?.any (· == '='))
    pure (⟨.word "#eq",line⟩ :: (← scan n false cs))
  | n+1,line,'!'::'='::cs => do
    guard (!cs.head?.any (· == '='))
    pure (⟨.word "#ne",line⟩ :: (← scan n false cs))
  | n+1,line,'?'::cs => do pure (⟨.word "#cond",line⟩ :: (← scan n false cs))
  | n+1,line,'>'::cs => do pure (⟨.word "#gt",line⟩ :: (← scan n false cs))
  | n+1,line,'<'::cs => do
    guard (!cs.head?.any (· == '!'))
    pure (⟨.word "#lt",line⟩ :: (← scan n false cs))
  | n+1,line,c::cs => do
    let (part,tail) ← JsProof.Test262.Runtime.Lex.read false line c cs
    pure (part.emit line (← scan n part.after tail))

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported generator argument token"
  pure ts

/-- Fixed words followed by a required operand use the no-LineTerminator
    restriction. Only i++ and count-- occur as postfix expressions. -/
def need : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,ts => do
    let ts ← take [x] ts
    match x with
    | .word "return" | .word "throw" | .word "yield" => need xs (← tight ts)
    | .word "i" | .word "count" =>
      match xs.head? with
      | some .increment | some (.word "#dec") => need xs (← tight ts)
      | _ => need xs ts
    | _ => need xs ts

def record (ts : Tokens) : Option (Shape × Tokens) := do
  let ts ← take [.lc,.word "value",.colon] ts
  let (v,ts) ← match ts with
    | ⟨.word "undefined",_⟩::tail => some (none,tail)
    | _ => do
      let (v,tail) ← numberToken ts
      pure (some v,tail)
  if let some ts := take [.comma,.word "done",.colon] ts then
    let (done,ts) ← booleanToken ts
    pure (⟨v,some done⟩,← take [.rc] ts)
  else pure (⟨v,none⟩,← take [.rc] ts)

def records : Nat → Read (List Shape)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← record ts
    if let some tail := take [.rb] (optionalComma ts) then
      pure ([x],tail)
    else
      let (xs,tail) ← records n (← take [.comma] ts)
      pure (x::xs,tail)

def expectedList (ts : Tokens) := do
  let ts ← take [.word "var",.word "expected",.eq,.lb] ts
  let (xs,ts) ← records 65 ts
  pure (xs,← take [.semi] ts)

def collect (acquire : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← need [.word "function",.word "collect_results",.lp,
    .word (if acquire then "iterable" else "iter"),.rp,.lc,
    .word "var",.word "ret",.eq,.lb,.rb,.semi,.word "var",.word "result",.semi] ts
  let ts ← if acquire then need [.word "var",.word "iter",.eq,.word "iterable",
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.semi] ts else some ts
  need [.word "do",.lc,.word "result",.eq,.word "iter",.dot,.word "next",.lp,.rp,.semi,
    .word "ret",.dot,.word "push",.lp,.word "result",.rp,.semi,.rc,.word "while",
    .lp,.bang,.word "result",.dot,.word "done",.rp,.semi,.word "return",.word "ret",.semi,.rc] ts

def delegate := need [.word "function",.star,.word "delegate",.lp,.word "iter",.rp,.lc,
  .word "return",.word "yield",.star,.word "iter",.semi,.rc]

def deep := take [.word "assert",.dot,.word "deepEqual",.lp]
def eqCheck := take [.word "assert",.dot,.word "sameValue",.lp]

def endCheck (ts : Tokens) := take [.rp,.semi] ts

end JsProof.Test262.SmDelegate
