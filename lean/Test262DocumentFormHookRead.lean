import Test262DocumentFormHookRun

/-!
The external host is always named document. A second form supplies an
ordinary local factory for deterministic controls. No other binding may
shadow the getter, method base, form or refusal flag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DocumentFormHook
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (take word)
open Assignments (ascii)
open ArrayLengthRestore (same)
open Values

abbrev lexAll := ArrayPrototypeIndex.lexAll

def localBinding (ts : Tokens) (used : List String) : Option (String × Tokens) := do
  let (s,t) ← localName ts
  guard (s != "document" && !used.contains s)
  return (s,t)

def host (ts : Tokens) : Option (Bool × String × Tokens) := do
  match ts with
  | ⟨.word "var",_⟩::t =>
    let (doc,t) ← localBinding t []
    let ⟨.lc,false⟩::t ← take [.eq,.lc,.word "createElement",.colon,.word "function",.lp,.rp,
      .lc,.word "return"] t | none
    return (true,doc,← take [.rc,.semi,.rc,.rc,.semi] t)
  | _ => return (false,"document",ts)

def branch (doc : String) (ts : Tokens) : Option Tokens := do
  take [.word "if",.lp,.word "typeof",.word doc,.word "!==",.str (ascii "undefined"),
    .both,.word "typeof",.word doc,.dot,.word "createElement",.same,.str (ascii "function"),
    .rp,.lc,.word "var"] ts

def tryDefine (obj getName : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (k,t) ← text (← take [.eq,.word "false",.semi,.word "try",.lc,.word "Object",.dot,
    .word "defineProperty",.lp,.word obj,.comma] ts)
  return (k,← take [.comma,.lc,.word "get",.colon,.word getName,.comma,.word "set",
    .colon,.word "void",.number 0,.rc,.rp,.semi,.rc,.word "catch",.lp] t)

def parse (ts : Tokens) : Option Program := do
  let (injected,doc,t) ← host ts
  let (fn,t) ← localBinding (← take [.word "function"] t) [doc]
  let ⟨.str s,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
  let (obj,t) ← localBinding (← branch doc (← take [.semi,.rc] t)) [doc,fn]
  let (refused,t) ← localBinding (← take [.eq,.word doc,.dot,.word "createElement",.lp,
    .str (ascii "form"),.rp,.semi,.word "var"] t) [doc,fn,obj]
  let (k,t) ← tryDefine obj fn t
  let (err,t) ← localBinding t [doc,fn,obj,refused]
  let (desc,t) ← localBinding (← take [.rp,.lc,.word refused,.eq,.word "true",.semi,.rc,
    .word "if",.lp,.bang,.word refused,.rp,.lc,.word "var"] t) [doc,fn,obj,refused,err]
  let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word obj,
    .comma,.str k,.rp,.semi] t
  let (field,t) ← word (← take [.word desc,.dot] (← same t))
  guard (field == "get" || (injected && field == "set"))
  let [] ← take [.rc,.rc] (← endAssert (← take [.comma,.word fn] t)) | none
  return ⟨injected,s,k,field == "get"⟩

end JsProof.Test262.DocumentFormHook
