import Test262HarnessNativeMatch

/-!
Two dense arrays, two exact callback bodies and both diagnostic templates. A newline between throw and new or between the parameter list and arrow is forbidden. Only cooked ASCII examples enter the model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessNative
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

structure Program where
  successes : List Text
  failures : List Text
  deriving Repr, Lean.ToExpr

namespace Decode

def template : List Char → Option (Text × List Char)
  | [] | '\\'::_ | '$'::'{'::_ => none
  | '`'::cs => some ([],cs)
  | '\r'::'\n'::cs | '\r'::cs => do
    let (s,t) ← template cs
    pure (10::s,t)
  | c::cs => do
    guard (c.toNat < 128)
    let (s,t) ← template cs
    pure (c.toNat::s,t)

def literal (cs : List Char) : Option (Lexeme × List Char) := do
  if let some tail := Negative.Header.takeText "${JSON.stringify(s)} should pass`" cs then
    return (.word "#pass",tail)
  if let some tail := Negative.Header.takeText "${JSON.stringify(s)} should fail`" cs then
    return (.word "#fail",tail)
  let (s,t) ← template cs
  pure (.str s,t)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'`'::cs => do
    let (token,rest) ← literal cs
    pure (⟨token,line⟩::(← scan fuel false rest))
  | fuel+1,line,c::cs => do
    let (part,rest) ← JsProof.Test262.Runtime.Lex.read false line c cs
    pure (part.emit line (← scan fuel part.after rest))

def cells : Nat → Tokens → Option (List Text × Tokens)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | 0,_ => none
  | fuel+1,ts => do
    let (s,t) ← textToken ts
    guard (s.all (fun u => decide (u < 128)))
    if let some t := take [.rb] t then return ([s],t)
    let (ss,t) ← cells fuel (← take [.comma] t)
    pure (s::ss,t)

def startBlock (ts : Tokens) : Option (List Text × Tokens) := do
  let (ss,t) ← cells 64 (← take [.lb] ts)
  guard (!ss.isEmpty)
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "s",.rp] t
  pure (ss,← take [.arrow,.lc] (← tight t))

def probe : List Lexeme := [.word "try",.lc,.word "validateNativeFunctionSource",.lp,.word "s",.rp,.semi]
def handler : List Lexeme := [.rc,.word "catch",.lp,.word "unused",.rp,.lc]

def mismatch (diagnostic : String) (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.word "throw"] ts)
  take [.word "new",.word "Error",.lp,.word diagnostic,.rp,.semi,.rc,.rc,.rp,.semi] t

end Decode

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := Decode.scan (cs.length+1) true cs | reject "syntax" "unsupported matcher token"
  return ts

def parse (ts : Tokens) : Option Program := do
  let (yes,t) ← Decode.startBlock ts
  let t ← Decode.mismatch "#pass" (← take Decode.handler (← take Decode.probe t))
  let (no,t) ← Decode.startBlock t
  let t ← take [.word "let",.word "fail",.eq,.word "false",.semi] t
  let t ← take [.word "fail",.eq,.word "true",.semi] (← take Decode.probe t)
  let t ← take [.rc,.word "if",.lp,.word "fail",.rp,.lc] (← take Decode.handler t)
  let [] ← Decode.mismatch "#fail" t | none
  pure ⟨yes,no⟩

end JsProof.Test262.HarnessNative
