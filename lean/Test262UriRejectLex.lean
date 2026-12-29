import Test262UriRejectRun

/-!
Restricted script tokens with two- or four-digit hexadecimal literals. The name of each loop variable is required at its comparison and increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode)
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open BufferSlots.Read (take finish)

namespace Read
abbrev Words := List Lexeme
abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

def hexadecimal (high : Nat) (xs : Input) : Option (Nat × Input) := do
  match xs with
  | c::d::rest =>
    match NumericText.digit 16 c.toNat with
    | none => some (high,xs)
    | some z => do
      let w ← NumericText.digit 16 d.toNat
      return ((high*16+z)*16+w,rest)
  | _ => some (high,xs)

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'0'::'x'::a::b::xs => do
      let x ← NumericText.digit 16 a.toNat
      let y ← NumericText.digit 16 b.toNat
      let (value,xs) ← hexadecimal (x*16+y) xs
      guard (!xs.head?.any idPart)
      return ⟨.number value,line⟩ :: (← scan n false xs)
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



def mode : Parser Mode
  | ⟨.word "decodeURI",_⟩::ts => some (.uri,ts)
  | ⟨.word "decodeURIComponent",_⟩::ts => some (.component,ts)
  | _ => none

def loop (name comparison : String) (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let ts ← take [.word "for",.lp,.word "var",.word name,.eq] ts
  let ⟨.number first,_⟩::ts := ts | none
  let ts ← take [.semi,.word name,.word comparison] ts
  let ⟨.number last,_⟩::ts := ts | none
  let ts ← NumericSpaces.Read.post (← take [.semi,.word name] ts)
  return (first,last,ts)

def handler : Words :=
  [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
   .word "instanceof",.word "URIError",.rp,.same,.word "true",.rp,.word "continue",.semi,.rc]

def whereCall (ts : Tokens) : Option (Mode × Tokens) := do
  let (m,ts) ← mode (← take [.word "try",.lc] ts)
  let ts ← take [.lp] ts
  return (m,ts)

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "URI" "unsupported URI token"

end JsProof.Test262.UriReject
