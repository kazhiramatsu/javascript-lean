import Test262CompoundAccessSyntax

/-!
Only the listed lexical bindings and statement order are admitted.
Read the expected constructor and all values from the source. Operator
and initializer vary independently. A separated return or throw fails.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open Compound.Read (operator)

def message (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then
    let (_,t) ← stringKey t
    return ← take [.rp,.semi] t
  take [.rp,.semi] t

def raised (t : Tokens) : Option (ErrorKind × Tokens) := do
  let t ← take [.word "throw"] t
  sameLine t
  if let some t := take [.word "new",.word "DummyError",.lp,.rp,.semi] t then
    return (.dummy,t)
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  return (.harness,← take [.rp,.semi] t)

def closure (t : Tokens) : Option (ErrorKind × Tokens) := do
  let (error,t) ← raised (← take [.word "function",.lp,.rp,.lc] t)
  return (error,← take [.rc] t)

def trial (t : Tokens) : Option (Trial × Tokens) := do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let expected ← match x with
    | "DummyError" => some Expected.dummy
    | "TypeError" => some Expected.typeError
    | _ => none
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "var",.word "base",.eq] t
  let (base,t) ← match t with
    | ⟨.word "null",_⟩::rest => some (Base.null,rest)
    | ⟨.word "undefined",_⟩::rest => some (Base.undef,rest)
    | ts => do pure (Base.object,← take [.lc,.rc] ts)
  let t ← take [.semi,.word "var",.word "prop",.eq] t
  let (property,t) ← if let some t := take [.lc,.word "toString",.colon] t then do
    let (e,t) ← closure t
    pure (KeyExpression.object e,← take [.rc] t)
  else do
    let (e,t) ← closure t
    pure (KeyExpression.call e,t)
  let (rhs,t) ← closure (← take [.semi,.word "var",.word "expr",.eq] t)
  let t ← take [.semi,.word "base",.lb,.word "prop"] t
  let t ← match property with
    | .call _ => take [.lp,.rp,.rb] t
    | .object _ => take [.rb] t
  let (op,t) ← operator t
  let t ← take [.word "expr",.lp,.rp,.semi,.rc] t
  return (⟨expected,base,property,op,rhs⟩,← message t)

def same : Tokens → Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp]

def nat : Reader Nat
  | ⟨.number n,_⟩::rest => some (n,rest)
  | _ => none

def expected (t : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take [.comma] t)
  return (v,← message t)

def count (t : Tokens) : Option (V × Tokens) := do
  expected (← take [.word "count"] (← same t))

def observation (t : Tokens) : Option (Observation × Tokens) := do
  let t ← take [.word "obj",.lb,.word "incr",.lp,.rp,.rb] (← same t)
  let (op,t) ← operator t
  let (value,t) ← expected (← take [.word "incr",.lp,.rp] t)
  let (idx,t) ← nat (← take [.word "obj",.lb] (← same t))
  let (stored,t) ← expected (← take [.rb] t)
  let (n,t) ← count t
  return (⟨op,value,idx,stored,n⟩,t)

def initial (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← nat (← take [.word "var",.word "count",.eq] t)
  return (n,← take [.semi] t)

def repetition (t : Tokens) : Option Repetition := do
  let (n,t) ← initial t
  let t ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi,
    .word "function",.word "incr",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (first,t) ← observation (← take [.increment,.word "count",.semi,.rc] t)
  let (index,t) ← nat (← take [.word "obj",.lb] t)
  let (v,t) ← literal (← take [.rb,.eq] t)
  let (second,[]) ← observation (← take [.semi] t) | none
  return ⟨n,first,index,v,second⟩

def conversion (t : Tokens) : Option ConversionTrial := do
  let (n,t) ← initial t
  let t ← take [.word "var",.word "prop",.eq,.lc,.word "toString",.colon,
    .word "function",.lp,.rp,.lc,.word "count"] t
  sameLine t
  let t ← take [.increment,.semi,.word "return"] t
  sameLine t
  let (.string property,t) ← stringKey t | none
  guard (decide (property = GeneratorMeta.ascii "p"))
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "base",.eq,.lc] t
  let (before,t) ← if let some t := take [.word "p",.colon] t then do
    let (v,t) ← literal t
    pure (some v,t)
  else pure (none,t)
  let (op,t) ← operator (← take [.rc,.semi,.word "base",.lb,.word "prop",.rb] t)
  let (rhs,t) ← literal t
  let (attempts,t) ← count (← take [.semi] t)
  let (stored,[]) ← expected (← take [.word "base",.dot,.word "p"] (← same t)) | none
  return ⟨n,property,before,op,rhs,attempts,stored⟩

def trials : Nat → Reader (List Trial)
  | 0,_ => none
  | fuel+1,t => do
    if let some (a,more) := trial t then
      let (as,rest) ← trials fuel more
      return (a::as,rest)
    return ([],t)
end Read

abbrev lexAll := Compound.lexAll
def parse (ts : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "function",.word "DummyError",.lp,.rp,.lc,.rc] ts then
    let (trials,t) ← Read.trials (t.length+1) t
    guard (!trials.isEmpty)
    if t.isEmpty then return .errors trials none
    return .errors trials (some (← Read.repetition t))
  return .conversion (← Read.conversion ts)
end JsProof.Test262.CompoundAccess
