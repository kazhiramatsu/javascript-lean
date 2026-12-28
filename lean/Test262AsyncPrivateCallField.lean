import Test262AsyncPrivateCallLex

/-!
Read the original helper as well as the class and the client. Only message string literals are operationally inert. Every assertion operand and the expectation of public absence are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)

namespace Read

def fieldValue (ts : Tokens) : Option (Form × Datum × Tokens) := do
  let t ← take [.word "#m",.assign,.word "async"] ts
  let t ← sameLine t
  match t with
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::rest =>
    let (d,t) ← literal rest
    pure (.arrow,d,← take [.semi] t)
  | _ =>
    let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
    let (d,t) ← literal (← sameLine t)
    pure (.field,d,← take [.semi,.rc,.semi] t)

def field (ts : Tokens) : Option (Program × Tokens) := do
  let (expr,t) ← classHead ts
  let (kind,d,t) ← fieldValue t
  let t ← take [.word "method",.lp,.rp,.lc,.word "return"] t
  let t ← take [.word "this",.dot,.word "#m",.lp,.rp,.semi,.rc] (← sameLine t)
  let t ← endClass expr t
  let t ← take [.word "let",.word "c",.assign,.word "new",.word "C",.lp,.rp,.semi] t
  let t ← take [.word "c",.dot,.word "method",.lp,.rp,.dot,.word "then",.lp,
    .lp,.word "value",.rp] t
  let t ← take [.arrow,.word "assert",.dot,.word "sameValue",.lp,.word "value",.comma]
    (← sameLine t)
  let (expected,t) ← literal t
  let t ← take [.rp,.rp] t
  pure (⟨kind,expr,d,expected,expected⟩,← endChain t)

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.text _,_⟩::t => take [.rp,.semi] t
  | _ => none

def assertStart (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def text (s : String) : Tag := .text ((bytes s).map Char.toNat)

def helper (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "ctorPromise",.semi,.word "function",.word "hasProp",
    .lp,.word "obj",.comma,.word "name",.comma,.word "expected",.comma,.word "msg",.rp,.lc] ts
  let t ← take [.word "var",.word "hasOwnProperty",.assign,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word "obj",.comma,.word "name",.rp,.semi] t
  let t ← take [.word "hasOwnProperty",.comma,.word "expected",.comma,.word "msg",.rp,.semi]
    (← assertStart t)
  let t ← take [.word "var",.word "hasProperty",.assign,.word "Reflect",.dot,.word "has",
    .lp,.word "obj",.comma,.word "name",.rp,.semi] t
  take [.word "hasProperty",.comma,.word "expected",.comma,.word "msg",.rp,.semi,.rc]
    (← assertStart t)

def has (subject : List Tag) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "hasProp",.lp] ts
  let t ← take subject t
  message (← take [.comma,text "#m",.comma,.word "false"] t)

def setup (ts : Tokens) : Option (Bool × Datum × Tokens) := do
  let t ← sameLine (← take [.word "async"] ts)
  let (generator,t) := match t with
    | ⟨.binary .multiply,_⟩::xs => (true,xs)
    | _ => (false,t)
  let t ← take [.word "#m",.lp,.rp,.lc,.word "return"] t
  let (result,t) ← literal (← sameLine t)
  let t ← take [.semi,.rc,.word "get",.word "ref",.lp,.rp,.lc,.word "return"] t
  let t ← take [.word "this",.dot,.word "#m",.semi,.rc,.word "constructor",.lp,.rp,.lc]
    (← sameLine t)
  let t ← has [.word "this"] t
  let t ← take [.word "typeof",.word "this",.dot,.word "#m",.comma,text "function",.rp,.semi]
    (← assertStart t)
  let t ← message (← take [.word "this",.dot,.word "ref",.comma,.word "this",.dot,.word "#m"]
    (← assertStart t))
  let t ← take [.word "this",.dot,.word "#m",.comma,.lp,.lp,.rp] (← assertStart t)
  let t ← take [.arrow,.word "this",.rp,.lp,.rp,.dot,.word "#m"] (← sameLine t)
  pure (generator,result,← message t)

end Read

end JsProof.Test262.AsyncPrivateCall
