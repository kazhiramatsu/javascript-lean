import Test262LiteralBigIntNames

/-!
The four uses of BigInt property names are read independently from the complete Script. The receiver, formal count, body, result and binding site matter. The right side of the binding initializer cannot use prototype-setter syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralBigInt
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Closure Registry fresh retrieve Probe)

structure Method where
  n : Nat
  body : Text
  via : Text
  expected : Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  field : Nat
  initial : Bool
  via : Text
  expected : Bool
  ordinary : Method
  derivedRead : Method
  pattern : Nat
  name : Text
  value : Text
  bound : Text
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open LiteralMethod.Read (number text same close whole take arrowless)

def flag : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def field (x : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← text (← take [.word x,.lb] (← same t))
  pure (s,← take [.rb] t)

def method (t : Tokens) (cls : Bool) : Option (Method × Tokens) := do
  let (n,t) ← number t
  let (result,t) ← text (← arrowless (← take [.lp,.rp,.lc] t))
  let t ← take [.semi,.rc,.rc] t
  let t ← if cls then take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] t
    else take [.semi] t
  let (s,t) ← field (if cls then "c" else "o") t
  let (expected,t) ← text (← take [.lp,.rp,.comma] t)
  pure (⟨n,result,s,expected⟩,← close t)

def script (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "let",.word "o",.eq,.lc] t)
  let (v,t) ← flag (← take [.colon] t)
  let (s,t) ← field "o" (← take [.rc,.semi] t)
  let (w,t) ← flag (← take [.comma] t)
  let (ordinary,t) ← method (← take [.word "o",.eq,.lc] (← close t)) false
  let (cls,t) ← method (← take [.word "class",.word "C",.lc] t) true
  let (pattern,t) ← number (← take [.word "let",.lc] t)
  let (name,t) ← text (← take [.colon,.word "a",.rc,.eq,.lc] t)
  guard (name ≠ ascii "__proto__")
  let (value,t) ← text (← take [.colon] t)
  let t ← take [.rc,.semi] t
  let (expected,t) ← text (← take [.word "a",.comma] (← same t))
  whole ⟨n,v,s,w,ordinary,cls,pattern,name,value,expected⟩ (← close t)
end Read

def parse := Read.script

end JsProof.Test262.LiteralBigInt
