import Test262BufferViewRun

/-!
Separate the testTypedArray.js entry and preserve direct calls, borrowed isView,
empty argument lists, class forwarding and reads of the actual .buffer property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferView
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Viewed


open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take finish ascii)
abbrev lex := BufferSlots.lex

namespace Read

def callee (alias : Bool) : List Lexeme :=
  if alias then [.word "isView",.lp]
  else [.word "ArrayBuffer",.dot,.word "isView",.lp]

def probe (alias : Bool) (arg : List Lexeme) (ts : Tokens) :
    Option (Bool × Tokens) := do
  let call := callee alias ++ arg ++ [.rp]
  if let some rest := take ([.word "assert",.lp] ++ call) ts then
    return (true,← finish rest)
  let r ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ call ++ [.comma]) ts
  let ⟨.word expected,_⟩ :: r := r | none
  guard (expected = "true" ∨ expected = "false")
  return (expected == "true",← finish r)

def arg : Tokens → Option (Argument × Tokens)
  | ts@(⟨.rp,_⟩ :: _) => some (.missing,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.primitive .undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.primitive .null,ts)
  | ⟨.word "DataView",_⟩ :: ts => some (.dataConstructor,ts)
  | ⟨.str s,_⟩ :: ts => some (.primitive (.text s),ts)
  | ⟨.number n,_⟩ :: ts => some (.primitive (.number (.ofNat n)),ts)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.object,ts)
  | ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: ts => some (.array,ts)
  | _ => none

def simple (alias : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let r ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ callee alias) ts
  let (v,r) ← arg r
  let ⟨.word expected,_⟩ :: r ← take [.rp,.comma] r | none
  guard (expected = "true" ∨ expected = "false")
  return (⟨v,expected == "true"⟩,← finish r)

def series (alias : Bool) : Nat → Tokens → Option (List Probe)
  | 0, _ => none
  | fuel+1, ts => do
    let (v,r) ← simple alias ts
    if r.isEmpty then return [v]
    return v :: (← series alias fuel r)

def buffer (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩ :: r ← take [.word "new",.word "ArrayBuffer",.lp] ts | none
  guard (n ≤ 65536)
  return (n,← take [.rp] r)

def data (sub : Bool) (ts : Tokens) : Option (Data × Tokens) := do
  let (n,r) ← buffer (← take [.word "new",.word (if sub then "DV" else "DataView"),.lp] ts)
  let ⟨.number off,_⟩ :: t ← take [.comma] r | none
  let ⟨.number count,_⟩ :: t ← take [.comma] t | none
  let r ← take [.rp] t
  if let some t := take [.dot,.word "buffer"] r then
    return (⟨n,off,count,sub,true⟩,t)
  return (⟨n,off,count,sub,false⟩,r)

def declaration (alias : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let name := if alias then "dv" else "sample"
  let (sub,r) := match take [.word "class",.word "DV",.word "extends",.word "DataView",.lc,.rc] ts with
    | some t => (true,t)
    | none => (false,ts)
  let r ← take [.word "var",.word name,.eq] r
  let (v,r) ← if let some (d,t) := data sub r then some (Argument.sample d,t) else do
    guard (!sub)
    let (n,t) ← buffer r
    pure (Argument.backing n,t)
  let (ok,r) ← probe alias [.word name] (← take [.semi] r)
  return (⟨v,ok⟩,r)

def ordinary (ts : Tokens) : Option Program := do
  if let some (q,[]) := declaration false ts then return ⟨none,[q]⟩
  return ⟨none,← series false 8 ts⟩

def batch (alias : Bool) (ts : Tokens) : Option (Batch × Tokens) := do
  let r ← take [.word "testWithAllTypedArrayConstructors",.lp,.word "function",.lp,.word "ctor"] ts
  if let some t := take [.rp,.lc] r then
    let (ok,t) ← probe alias [.word "ctor"] t
    let t ← take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi] t
    return (⟨alias,.constructorValue,ok⟩,t)
  let r ← take [.comma,.word "makeCtorArg",.rp,.lc] r
  let (sub,t) := match take [.word "class",.word "TA",.word "extends",.word "ctor",.lc,.rc] r with
    | some v => (true,v)
    | none => (false,r)
  let t ← take [.word "var",.word "sample",.eq,.word "new",.word (if sub then "TA" else "ctor"),
    .lp,.word "makeCtorArg",.lp,.number 0,.rp,.rp] t
  let (mode,r) ← if let some v := take [.dot,.word "buffer"] t then do
    guard (!sub)
    pure (Mode.buffer,v)
  else some (if sub then Mode.derived else Mode.direct,t)
  let (ok,r) ← probe alias [.word "sample"] (← take [.semi] r)
  return (⟨alias,mode,ok⟩,← take [.rc,.rp,.semi] r)

def typed (ts : Tokens) : Option Program := do
  if let some r := take [.word "var",.word "isView",.eq,.word "ArrayBuffer",.dot,
      .word "isView",.semi] ts then
    let (b,r) ← batch true r
    let (d,r) ← declaration true r
    return ⟨some b,d :: (← series true 8 r)⟩
  let (b,[]) ← batch false ts | none
  return ⟨some b,[]⟩

end Read

def parse (ts : Tokens) : Option Program := Read.ordinary ts <|> Read.typed ts

end JsProof.Test262.BufferView
