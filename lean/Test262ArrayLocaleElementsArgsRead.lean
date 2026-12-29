import Test262ArrayLocaleLex

/-!
A table of immutable dense argument arrays, two separate nullish loops
and a spy guarded by absence of Intl. The sole template substitution is
a primitive string label. Every method return is checked on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Args
open ProtoRealm.Read (take Reader)
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii)

abbrev Tokens := Runtime.Tokens
def lexAll := ArrayLocaleLex.lexAll

inductive Arg where
  | missing | unique | label (value : Text)
  deriving Repr, Lean.ToExpr

structure Row where
  label : Text
  args : List Arg
  deriving Repr, Lean.ToExpr

structure Program where
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def arg : Reader Arg
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.word "unique",_⟩::t => some (.unique,t)
  | ⟨.str s,_⟩::t => some (.label s,t)
  | _ => none

def args : Nat → Reader (List Arg)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (a,t) ← arg t
    if let some t := take [.rb] t then return ([a],t)
    let (xs,t) ← args n (← take [.comma] t)
    return (a::xs,t)

def rows : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb,.semi] t then return ([],t)
    let ⟨.str s,_⟩::t ← take [.lc,.word "label",.colon] t | none
    let (xs,t) ← args 9 (← take [.comma,.word "args",.colon,.lb] t)
    let (tail,t) ← rows n (← take [.rc,.comma] t)
    return (⟨s,xs⟩::tail,t)

def start (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "unique",.eq,.lc,.word "toString",.lp,.rp,.lc,
    .word "return"] t
  let ⟨.str _,false⟩::t := t | none
  take [.semi,.rc,.rc,.semi,.word "const",.word "testCases",.eq,.lb] t

def loop (extra : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const",.lc,.word "label",.comma,.word "args"] t
  let t ← if extra then take [.comma,.word "expectedArgs"] t else some t
  take [.rc,.word "of",.word "testCases",.rp,.lc] t

def sample (name : String) (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp,.lb,.word name,.rb,.dot,
    .word "toLocaleString",.lp,.word "...",.word "args",.rp,.comma] t

def skip (isNull : Bool) (t : Tokens) : Option Tokens := do
  let t ← sample (if isNull then "null" else "undefined") (← loop isNull t)
  take [.str [],.comma,.word "#label",.rp,.semi,.rc] t

def spy (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "typeof",.word "Intl",.word "!==",
    .str (ascii "object"),.rp,.lc] t
  let t ← take [.word "const",.word "spy",.eq,.lc,.word "toLocaleString",.lp,.word "...",
    .word "receivedArgs",.rp,.lc] (← loop false t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "receivedArgs",
    .comma,.lb,.rb,.comma,.word "#label",.rp,.semi,.word "return"] t
  let ⟨.str answer,false⟩::t := t | none
  guard (answer = ascii "ok")
  let t ← sample "spy" (← take [.semi,.rc,.rc,.semi] t)
  take [.str answer,.rp,.semi,.rc,.rc] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (rows,t) ← Read.rows 17 (← Read.start ts)
  let [] ← Read.spy (← Read.skip true (← Read.skip false t)) | none
  return ⟨rows⟩

end Args
end JsProof.Test262.ArrayLocaleElements
