import Test262LiteralMethodStaticRead

/-!
Scripts with detached calls, a receiver field and three independent actual argument identities, and non-reserved property names. Strict directives and automatic semicolon insertion at the async method declaration preserve token boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)

namespace Read

def arrowless (t : Tokens) : Option Tokens := do
  let ⟨.word "return",_⟩::⟨x,false⟩::t := t | none
  pure (⟨x,false⟩::t)

def detached (hasGlobal : Bool) (ts : Tokens) : Option Program := do
  let t ← if hasGlobal then do
      let t ← take [.word "var",.word "global",.eq,.lp,.word "function",.lp,.rp,.lc] ts
      take [.word "this",.semi,.rc,.lp,.rp,.rp,.semi] (← arrowless t)
    else some ts
  let t ← take [.word "var",.word "thisValue",.eq,.word "null",.semi] t
  let (gen,t) := star (← take [.word "var",.word "method",.eq,.lc] t)
  let t ← take [.word "method",.lp,.rp,.lc] t
  let (strict,t) ← match t with
    | ⟨.str s,_⟩::⟨.semi,_⟩::t => if s = ascii "use strict" then some (true,t) else none
    | _ => some (false,t)
  let t ← take [.word "thisValue",.eq,.word "this",.semi,.rc,.rc,.dot,.word "method",.semi] t
  let t ← call gen (← take [.word "method",.lp,.rp] t)
  let ⟨.word x,_⟩::t ← take [.word "thisValue",.comma] (← same t) | none
  guard (x == "undefined" || (hasGlobal && x == "global"))
  -- Preserve presence of the global initializer, including a strict inner body.
  guard (hasGlobal == (x == "global"))
  whole (.detached gen strict hasGlobal) (← close t)

def fresh (name : String) := take [.word "var",.word name,.eq,.lc,.rc,.semi]

def ref (binding : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.word x,_⟩::t ← take [.word binding,.comma] (← same ts) | none
  let n ← match x with
    | "value1" => some 0
    | "value2" => some 1
    | "value3" => some 2
    | _ => none
  pure (n,← close t)

def params (ts : Tokens) : Option Program := do
  let t ← fresh "value3" (← fresh "value2" (← fresh "value1" ts))
  let t ← take [.word "var",.word "arg1",.comma,.word "arg2",.comma,.word "arg3",.semi] t
  let (gen,t) := star (← take [.word "var",.word "obj",.eq,.lc] t)
  let t ← take [.word "method",.lp,.word "a",.comma,.word "b",.comma,.word "c",.rp,.lc] t
  let t ← take [.word "arg1",.eq,.word "a",.semi,.word "arg2",.eq,.word "b",.semi] t
  let t ← take [.word "arg3",.eq,.word "c",.semi,.rc,.rc,.semi] t
  let t ← take [.word "obj",.dot,.word "method",.lp] t
  let t ← call gen (← take [.word "value1",.comma,.word "value2",.comma,.word "value3",.rp] t)
  let (i,t) ← ref "arg1" t
  let (j,t) ← ref "arg2" t
  let (k,t) ← ref "arg3" t
  whole (.parameters gen i j k) t

def construct (t : Tokens) : Option Program := do
  let t ← take [.rp,.lc,.rc,.rc,.semi] t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "new",.word "obj",.dot,.word "method"] t
  whole .construct (← take [.lp,.rp,.semi,.rc,.rp,.semi] t)

def yieldArgument (outer : Option Text) (t : Tokens) : Option Program := do
  let (name,t) ← match outer with
    | some _ => do pure ("x",← take [.word "x",.eq,.word "yield",.rp,.lc] t)
    | none => do pure ("yield",← take [.word "yield",.rp,.lc] t)
  let t ← take [.word name,.semi,.rc,.rc,.semi] (← arrowless t)
  let t ← take [.word "obj",.dot,.word "method",.lp] (← same t)
  let (v,t) ← match outer with
    | some x => some (x,t)
    | none => text t
  let (want,t) ← text (← take [.rp,.comma] t)
  whole (.yieldParameter outer.isSome v want) (← close t)

def promise (ts : Tokens) : Option Program := do
  let ⟨.word "async",_⟩::⟨.word "method",false⟩::t := ts | none
  let t ← take [.lp,.rp,.lc,.rc,.rc] t
  let t ← match t with
    | ⟨.semi,_⟩::t => some t
    | ⟨x,true⟩::t => some (⟨x,true⟩::t)
    | _ => none
  let t ← take [.word "var",.word "p",.eq,.word "obj",.dot,.word "method",.lp,.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "p",.word "instanceof",.word "Promise"] t
  whole .promise (← close t)

def object (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "obj",.eq,.lc] ts
  match t with
  | ⟨.word "async",_⟩::_ => promise t
  | ⟨.word "method",_⟩::⟨.lp,_⟩::t =>
    match t with
    | ⟨.rp,_⟩::_ => construct t
    | _ => yieldArgument none t
  | _ => none

def defaultValue (ts : Tokens) : Option Program := do
  let (v,t) ← text (← take [.word "var",.word "yield",.eq] ts)
  let t ← take [.semi,.word "var",.word "obj",.eq,.lc,.word "method",.lp] t
  yieldArgument (some v) t

def specialBody (name : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← arrowless (← take [.word name,.lp,.rp,.lc] t))
  pure (n,← take [.semi,.rc,.comma] t)

def specialCheck (name : String) (t : Tokens) : Option (Nat × Tokens) := do
  result (← take [.word "o",.dot,.word name,.lp,.rp] (← same t))

def special (ts : Tokens) : Option Program := do
  let (v,t) ← specialBody "eval" (← take [.word "var",.word "o",.eq,.lc] ts)
  let (w,t) ← specialBody "arguments" t
  let (x,t) ← specialCheck "eval" (← take [.rc,.semi] t)
  let (y,t) ← specialCheck "arguments" t
  whole (.special v w x y) t

end Read

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "class",_⟩::_ => pure (.staticBlock (← Read.binding ts))
  | ⟨.lp,_⟩::t =>
    let (n,t) ← Read.number (← Read.take [.lc,.word "yield",.colon] t)
    Read.whole (.label n) (← Read.take [.rc,.rp,.semi] t)
  | ⟨.word "var",_⟩::⟨.word x,_⟩::_ =>
    match x with
    | "global" | "thisValue" => Read.detached (x == "global") ts
    | "obj" => Read.object ts
    | "o" => Read.special ts
    | "value1" => Read.params ts
    | "await" => Read.awaitName ts
    | "yield" => Read.defaultValue ts <|> Read.shorthand x ts
    | "let" => Read.shorthand x ts
    | _ => none
  | _ => none

end JsProof.Test262.LiteralMethod
