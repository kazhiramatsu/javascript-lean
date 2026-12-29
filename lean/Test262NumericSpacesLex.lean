import Test262NumericSpacesRun
import Test262BufferSlotsRead

/-!
The extra punctuators use tags outside the identifier alphabet. Every other token retains the ordinary runtime line flag and tokenization rule.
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
abbrev Words := List Lexeme
abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::xs => do return ⟨.word "!==",line⟩ :: (← scan n false xs)
  | n+1,line,'<'::'='::xs => do return ⟨.word "<=",line⟩ :: (← scan n false xs)
  | n+1,line,'<'::xs => do return ⟨.word "<",line⟩ :: (← scan n false xs)
  | n+1,line,'>'::'='::xs => do return ⟨.word ">=",line⟩ :: (← scan n false xs)
  | n+1,line,'>'::xs => do return ⟨.word ">",line⟩ :: (← scan n false xs)
  | n+1,line,'|'::'|'::xs => do return ⟨.word "||",line⟩ :: (← scan n false xs)
  | n+1,line,'%'::xs => do return ⟨.word "%",line⟩ :: (← scan n false xs)
  | n+1,line,x::xs => do
      let (p,tail) ← Runtime.Lex.read false line x xs
      let rem ← scan n p.after tail
      return p.emit line rem

def literal : Parser Text
  | ⟨.str s,_⟩::ts => some (s,ts)
  | _ => none

def strings : Parser (List Text)
  | ⟨.str s,_⟩::⟨.rb,_⟩::ts => some ([s],ts)
  | ⟨.str s,_⟩::⟨.comma,_⟩::ts => do
      let (ss,ts) ← strings ts
      return (s::ss,ts)
  | _ => none

def table (name : String) (ts : Tokens) : Option (List Text × Tokens) := do
  let ts ← take [.word "var",.word name,.eq,.lb] ts
  let (ss,ts) ← strings ts
  let ts ← take [.semi] ts
  return (ss,ts)

def post : Tokens → Option Tokens
  | ⟨.increment,false⟩::ts => take [.rp,.lc] ts
  | _ => none

def loop (last : Nat) (ts : Tokens) : Option Tokens := do
  post (← take [.word "for",.lp,.word "var",.word "i",.eq,.number 2,.semi,
    .word "i",.word "<=",.number last,.semi,.word "i"] ts)

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "numeric-space" "unsupported loop token"

end JsProof.Test262.NumericSpaces
