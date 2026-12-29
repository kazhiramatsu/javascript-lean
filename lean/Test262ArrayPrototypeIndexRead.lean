import Test262ArrayPrototypeIndexRun

/-!
The inequality must be one contiguous token. Each failure body is a
literal diagnostic plus the same read as in the conditional. The
successful path never needs to format the diagnostic. The finally
clause deletes exactly the previously defined prototype index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ArrayPrototypeIndex
open Values
open EnumerateOwnFlag (localName text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take)
open ArrayHiddenIndex (indexText)
open ArrayLengthRestore (natural)

def step (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '=' :: '=' :: tail => some (.symbol (.word "!=="),tail)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (part,tail) ← step line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported array prototype token"

def prototype : List Lexeme := [.word "Array",.dot,.word "prototype"]

def finish (i : Nat) (ts : Tokens) : Option Tokens :=
  take ([.rc,.word "finally",.lc,.word "delete"] ++ prototype ++
    [.lb,.number i,.rb,.semi,.rc]) ts

def diagnostic (what : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.rp,.lc,.word "throw"] ts | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  take ([.plus] ++ what ++ [.rp,.semi,.rc]) t

def startTry := take ([.word "try",.lc,.word "Object",.dot,.word "defineProperty",.lp]
  ++ prototype ++ [.comma])

def nextArray (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName (← take [.rc,.rp,.semi,.word "var"] ts)
  guard (x != "Test262Error")
  return (x,← take [.eq,.lb,.rb,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word x,.comma] t)

def parse (ts : Tokens) : Option Program := do
  let (i,t) ← indexText (← startTry ts)
  let (v,t) ← natural (← take [.comma,.lc,.word "value",.colon] t)
  let (x,t) ← nextArray (← take [.comma,.word "configurable",.colon,.word "true"] t)
  let k := Lexeme.str ((Nat.toDigits 10 i).map Char.toNat)
  let ownCall := [Lexeme.word x,.dot,.word "hasOwnProperty",.lp,k,.rp]
  let t ← take ([k,.comma,.lc,.word "configurable",.colon,.word "false",.rc,.rp,
    .semi,.word "if",.lp,.bang] ++ ownCall) t
  let t ← diagnostic ownCall t
  let base := prototype ++ [.lb,.number i,.rb]
  let (n,t) ← natural (← take ([.word "if",.lp] ++ base ++ [.word "!=="]) t)
  let t ← diagnostic base t
  let typeofRead := [Lexeme.word "typeof",.word x,.lb,.number i,.rb]
  let (ty,t) ← text (← take ([.word "if",.lp] ++ typeofRead ++ [.word "!=="]) t)
  let [] ← finish i (← diagnostic typeofRead t) | none
  return ⟨i,v,n,ty⟩

end JsProof.Test262.ArrayPrototypeIndex
