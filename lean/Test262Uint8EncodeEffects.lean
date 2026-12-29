import Test262Uint8EncodeRead

/-!
Bounded grammar for the observable accessor case. Independent reads bind the wrapped value, both expected call counts, input bytes, printed results, and the destination byte observed by the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Encode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text
open Uint8Guard (Method Config Hook key)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read (Parts Parser take vector octet number text allocate same bind)
open Uint8Guard.Read (consume getter reset step raise empty)

namespace Read

def label : Parts := [.lc,.word "alphabet",.colon]
def throwing (message : String) :=
  reset "toStringCalls" ++ bind "throwyToString" ++
  [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc] ++ step "toStringCalls" ++
  raise message ++ [.rc,.rc,.semi]

def accessor (name slot : String) (body : Parts) : Parser Text := fun ts => do
  let terms := empty name ++ [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma,
    Uint8Store.Read.str slot,.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] ++
    body ++ [.word "return"]
  let ⟨.str v,false⟩::ts ← consume false terms ts | none
  return (v,← take [.semi,.rc,.rc,.rp,.semi] ts)

def measured (name : String) : Parser Nat := fun ts => do
  let (n,ts) ← number (← take (same ++ [.word name,.comma]) ts)
  return (n,← take [.rp,.semi] ts)

def invalid : Parser (Nat × Text × Nat) := fun ts => do
  let (n,ts) ← number (← take (fail ++ before) ts)
  guard (n ≤ 4096)
  let (s,ts) ← text (← take (after ++ label ++ [.word "Object",.lp]) ts)
  let terms := [.rp,.rc] ++ close ++ throwing "toString called on alphabet value" ++
    fail ++ before ++ [.number n] ++ after ++ label ++ [.word "throwyToString",.rc] ++ close
  let (hits,ts) ← measured "toStringCalls" (← consume false terms ts)
  return ((n,s,hits),ts)

def counted : Parser (List Nat × Text × Text × Nat) := fun ts => do
  let (a,ts) ← accessor "base64UrlOptions" "alphabet" (step "alphabetAccesses")
    (← take (reset "alphabetAccesses") ts)
  let (v,ts) ← vector (← take (same ++ before) ts)
  let (result,ts) ← text (← take (after ++ [.word "base64UrlOptions",.rp,.comma]) ts)
  let (hits,ts) ← measured "alphabetAccesses" (← take [.rp,.semi] ts)
  return ((v,a,result,hits),ts)

def index : Parts := [.word "array",.lb,.number 0,.rb]

def update : Parser (Nat × Nat × Text × Text × Nat) := fun ts => do
  let (x,ts) ← octet (← take (bind "array" ++ allocate ++ [.lb]) ts)
  let name := "receiverMutatingOptions"
  let words := [.rb,.rp,.semi] ++ empty name ++ [.word "Object",.dot,.word "defineProperty",
    .lp,.word name,.comma,Uint8Store.Read.str "alphabet",.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc] ++ index ++ [.eq]
  let (y,ts) ← octet (← take words ts)
  let ⟨.str a,false⟩::ts ← take [.semi,.word "return"] ts | none
  let rest := [.semi,.rc,.rc,.rp,.semi] ++ bind "result" ++
    [.word "array",.dot,.word "toBase64",.lp,.word name,.rp,.semi] ++
    same ++ [.word "result",.comma]
  let (result,ts) ← text (← take rest ts)
  let (inspected,ts) ← octet (← take ([.rp,.semi] ++ same ++ index ++ [.comma]) ts)
  return ((x,y,a,result,inspected),← take [.rp,.semi] ts)

def effects (ts : Tokens) : Option Effects := do
  let ((n,w,calls),ts) ← invalid ts
  let ((v,a,text1,hits),ts) ← counted ts
  let ((x,y,b,text2,last),[]) ← update ts | none
  return ⟨n,w,calls,v,a,text1,hits,x,y,b,text2,last⟩

end Read

def lex := Uint8Guard.lex

def parse (ts : Tokens) : Option Program := do
  if Uint8Guard.Read.has "throwyToString" ts then return .effects (← Read.effects ts)
  else
    let (p@(_::_),[]) ← Read.rows (ts.length+1) ts | none
    return .plain p

end JsProof.Test262.Uint8Encode
