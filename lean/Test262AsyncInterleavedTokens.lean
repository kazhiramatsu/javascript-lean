import Test262AsyncInterleavedSound
import Test262AsyncFromSyncSyntax

/-!
Require the complete user-supplied expected array and all comparison
arguments. Treat postfix decrement as one punctuator. Less-than and
greater-than do not absorb shifts, compound operators, or HTML comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight start)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '-', '-' :: '>' :: _ => none
  | '-', '-' :: cs => some (.symbol (.word "--"),cs)
  | '<', '!' :: _ | '<', '=' :: _ | '>', '=' :: _ | '>', '>' :: _ | '<', '<' :: _ => none
  | '<',cs => some (.symbol (.word "<"),cs)
  | '>',cs => some (.symbol (.word ">"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,ts) ← piece line c cs
    let tail ← scan n part.after ts
    pure (part.emit line tail)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "async-interleaved" "unsupported interleaving token"

def field : Tokens → Option (Entry × Tokens)
  | ⟨.str units,_⟩ :: ts => some (.text units,ts)
  | ⟨.number n,_⟩ :: ts => some (.number n,ts)
  | _ => none

def fields : Nat → Tokens → Option (List Entry × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← field ts
    match take [.comma] ts with
    | none => pure ([x],← take [.rb,.semi] ts)
    | some more => do
      let (xs,ts) ← fields n more
      pure (x::xs,ts)

def declarations (ts : Tokens) : Option (List Entry × Tokens) := do
  let ts ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,.word "const",
    .word "expected",.eq,.lb] ts
  fields 13 ts

def compare := take [.word "function",.word "checkAssertions",.lp,.rp,.lc,.word "assert",
  .dot,.word "compareArray",.lp,.word "actual",.comma,.word "expected",.comma,
  .str (ascii "Async/await and promises should be interleaved"),.rp,.semi,.rc]

def append (items : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word "actual",.dot,.word "push",.lp] ++ items ++ [.rp,.semi]) ts

def done : List Lexeme :=
  [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

end JsProof.Test262.Interleaved
