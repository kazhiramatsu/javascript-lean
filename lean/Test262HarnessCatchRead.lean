import Test262HarnessCatchRun

/-!
Use the runtime lexer except for the indivisible !== operator and a single exact template in an unentered error branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessCatch
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'!'::'='::'='::cs => do
    pure (⟨.word "#neq",line⟩ :: (← scan fuel false cs))
  | fuel+1,line,'`'::cs => do
    let body := bytes "Expected error message: ${err.message}`"
    guard (cs.take body.length = body)
    pure (⟨.word "#format",line⟩ :: (← scan fuel false (cs.drop body.length)))
  | fuel+1,line,c::cs => do
    let (part,tail) ← JsProof.Test262.Runtime.Lex.read false line c cs
    let ts ← scan fuel part.after tail
    pure (part.emit line ts)

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported helper assertion token"
  pure ts

namespace Decode
open HarnessSelf (Read errorStart)

def entries : Nat → Read (List Nat)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← numberToken ts
    guard (x < 10)
    match take [.comma] t with
    | some t => do
      let (xs,t) ← entries n t
      pure (x::xs,t)
    | none => pure ([x],← take [.rb] t)

def sequence (ts : Tokens) : Option (List Nat × Tokens) := do
  let (xs,t) ← entries 32 (← take [.word "checkSequence",.lp,.lb] ts)
  pure (xs,← take [.rp] t)

def host : Read Text := fun t => do
  let t ← take [.word "var",.word "$262",.eq,.lc,.word "detachArrayBuffer",.lp,.rp,.lc,
    .word "throw"] t
  let (msg,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] (← tight t))
  pure (msg,← take [.rp,.semi,.rc,.comma,.word "destroy",.lp,.rp,.lc,.rc,.rc,.semi] t)

def beginTry := take [.word "var",.word "threw",.eq,.word "false",.semi,.word "try",.lc]

def invocation : Read Call := fun t => do
  if let some t := take [.word "assert",.lp] t then
    let (before,t) ← sequence t
    let (inside,t) ← sequence (← beginTry (← take [.rp,.semi] t))
    return (.order before inside,t)
  if let some t := beginTry t then
    let t ← tight (← take [.word "testTypedArrayConversions",.lp,.lc,.rc,.comma,.lp,.rp] t)
    return (.typed,← take [.arrow,.lc,.rc,.rp] t)
  let stub := host t
  let t ← take [.word "var",.word "ab",.eq,.word "new",.word "ArrayBuffer",
    .lp,.number 1,.rp,.semi] ((stub.map Prod.snd).getD t)
  pure (.detach (stub.map Prod.fst),← take [.word "$DETACHBUFFER",.lp,.word "ab",.rp] (← beginTry t))

def expected : Read String := fun t => do
  let (⟨.word n,_⟩::t) ← take [.word "if",.lp,.word "err",.dot,.word "constructor",
    .word "#neq"] t | none
  guard (["Test262Error","TypeError","ReferenceError","Error"].contains n)
  let (_,t) ← textToken (← errorStart (← take [.rp,.lc] t))
  let (_,t) ← textToken (← take [.plus,.word "err",.dot,.word "constructor",.dot,.word "name",.plus] t)
  pure (n,← take [.rp,.semi,.rc] t)

def diagnosticText : Read Text := fun t => do
  let (msg,t) ← textToken (← take [.word "if",.lp,.word "err",.dot,.word "message",.word "#neq"] t)
  pure (msg,← take [.word "#format",.rp,.semi,.rc] (← errorStart (← take [.rp,.lc] t)))

def isStub : Call → Bool
  | .detach (some _) => true
  | _ => false
end Decode

def parse (ts : Tokens) : Option Program := do
  let (body,t) ← Decode.invocation ts
  let (name,t) ← Decode.expected (← take [.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc,
    .word "threw",.eq,.word "true",.semi] t)
  let text := Decode.diagnosticText t
  guard (text.isSome = Decode.isStub body)
  let t ← take [.rc,.word "if",.lp,.word "threw",.same,.word "false",.rp,.lc]
    ((text.map Prod.snd).getD t)
  let (_,t) ← textToken (← HarnessSelf.errorStart t)
  let [] ← take [.rp,.semi,.rc] t | none
  pure ⟨body,name,text.map Prod.fst⟩

end JsProof.Test262.HarnessCatch
