import Test262ShadowBaseOutcome
import Test262GlobalPrimitiveRead

/-!
Whole-script grammar for ordinary links and descriptor probes. The
configuration literal in the instance script is fixed except for the
tested string. All expected fields and type strings stay in the AST.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowBase
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)

def lex := GlobalVisibility.lex

def site : Tokens → Option (Site × Tokens)
  | ⟨.word "ShadowRealm",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::
      ⟨.dot,_⟩::⟨.word "evaluate",_⟩::ts => some (.evaluate,ts)
  | ⟨.word "ShadowRealm",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::
      ⟨.dot,_⟩::⟨.word "importValue",_⟩::ts => some (.importValue,ts)
  | ⟨.word "ShadowRealm",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::ts => some (.proto,ts)
  | ⟨.word "ShadowRealm",_⟩::ts => some (.ctor,ts)
  | ⟨.word "this",_⟩::ts => some (.global,ts)
  | _ => none

def key : Tokens → Option (Key × Tokens)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "toStringTag",_⟩::ts => some (tag,ts)
  | ⟨.str s,_⟩::ts => some (.string s,ts)
  | _ => none

def expectation : Tokens → Option (Option V × Tokens)
  | ⟨.word "value",_⟩::⟨.colon,_⟩::⟨.str s,_⟩::⟨.comma,_⟩::ts =>
    some (some (.primitive (.text s)),ts)
  | ⟨.word "value",_⟩::⟨.colon,_⟩::⟨.number n,_⟩::⟨.comma,_⟩::ts =>
    if n ≤ 2 then some (some (num n),ts) else none
  | ts => some (none,ts)

def field (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word name,.colon] ts
  boolean t

def request (ts : Tokens) : Option Spec := do
  let t ← take [.comma,.lc] ts
  let (v,t) ← expectation t
  let (w,e,c,t) ←
    if let ⟨.word "writable",_⟩::_ := t then do
      let (w,t) ← field "writable" t
      let (c,t) ← field "configurable" (← take [.comma] t)
      let (e,t) ← field "enumerable" (← take [.comma] t)
      pure (w,e,c,t)
    else do
      let (e,t) ← field "enumerable" t
      let (w,t) ← field "writable" (← take [.comma] t)
      let (c,t) ← field "configurable" (← take [.comma] t)
      pure (w,e,c,t)
  let t := match t with | ⟨.comma,_⟩::xs => xs | _ => t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨v,w,e,c⟩

def descriptor (ts : Tokens) : Option Program := do
  let (s,t) ← site (← take [.word "verifyProperty",.lp] ts)
  let (k,t) ← key (← take [.comma] t)
  return .descriptor s k (← request t)

def install (ts : Tokens) : Option Program := do
  let decl : List Lexeme := [.word "Object",.dot,.word "defineProperty",.lp,.word "realm",.comma,
    .str (ascii "foo"),.comma,.lc]
  let t ← take [.word "const",.word "realm",.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi,
    .word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,.word "realm",.rp,.rp,.semi] ts
  let t ← take (decl ++ [.word "configurable",.colon,.word "true",.rc,.rp,.semi,
    .word "assert",.lp,.word "realm",.dot,.word "hasOwnProperty",.lp,.str (ascii "foo"),.rp]) t
  let t ← message t
  let (s,t) ← string (← take (decl ++ [.word "value",.colon]) t)
  let t ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "configurable",.colon,
    .word "true",.comma,.word "enumerable",.colon,.word "false",.comma,.rc,.rp,.semi,
    .word "verifyProperty",.lp,.word "realm",.comma,.str (ascii "foo")] t
  return .install s (← request t)

def createdInstances (s : Text) (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "realm",.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi,
    .word "assert",.lp,.word "realm",.word "instanceof",.word "ShadowRealm",.rp,.semi] ts
  let t ← GlobalPrimitive.start [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "realm",.rp] t
  let t ← message (← take [.word "ShadowRealm",.dot,.word "prototype"] t)
  let t ← take [.word "var",.word "otherRealm",.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi,
    .word "assert",.dot,.word "notSameValue",.lp,.word "realm",.comma,.word "otherRealm"] t
  let [] ← message t | none
  return .instances s

def constructorCase (ts : Tokens) : Option Program := do
  let (s,t) ← string (← GlobalPrimitive.start [.word "typeof",.word "ShadowRealm"] ts)
  let t ← message t
  match t with
  | ⟨.word "var",_⟩::_ => createdInstances s t
  | _ =>
    let t ← take [.word "assert",.lp,.word "isConstructor",.lp,.word "ShadowRealm",.rp,.rp,.semi] t
    let t ← GlobalPrimitive.start [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "ShadowRealm",.rp] t
    let [] ← take [.word "Function",.dot,.word "prototype",.rp,.semi,.word "new",.word "ShadowRealm",
      .lp,.rp,.semi] t | none
    return .ctor s

def inheritCase (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp] ts
  let (s,t) ← site t
  guard (s ≠ .global)
  let ⟨.word name,_⟩::t ← take [.rp,.comma] t | none
  let id ← match name with | "Object" => some 0 | "Function" => some 1 | _ => none
  let [] ← take [.dot,.word "prototype",.rp,.semi] t | none
  return .parent s id

def extensible (ts : Tokens) : Option Program := do
  let t ← GlobalPrimitive.start [.word "Object",.dot,.word "isExtensible",.lp,.word "ShadowRealm",.rp] ts
  let (want,t) ← boolean t
  let [] ← take [.rp,.semi] t | none
  return .extensible want

def parse (ts : Tokens) : Option Program :=
  descriptor ts <|> install ts <|> constructorCase ts <|> inheritCase ts <|> extensible ts

end JsProof.Test262.ShadowBase
