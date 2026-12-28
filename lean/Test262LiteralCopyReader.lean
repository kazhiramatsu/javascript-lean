import Test262LiteralCopyProxy
import Test262BindingLex

/-!
The ellipsis token and the strict inequality token must be contiguous. The complete grammar checks actual declaration order, helper arguments, fresh symbols, returned own-key arrays, exclusion names, descriptor flags and trap bodies. Variable names are fixed to avoid capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Values (Text)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Tokens Lexeme)
open LiteralMethod.Read (take whole arrowless)

def token (line : Bool) (c : Char) (cs : List Char) :=
  match c,cs with
  | '!', '='::'='::rest => some (Runtime.Lex.Part.symbol (.word "!=="),rest)
  | _,_ => Destructuring.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,more) ← token line c cs
    let tail ← scan fuel part.after more
    pure (part.emit line tail)

def lex (src : String) : JsProof.Result Tokens :=
  let chars := bytes src
  match scan (chars.length+1) true chars with
  | some ts => .ok ts
  | none => reject "syntax" "object copy"

namespace Read

def binding (x : String) := take [.word "var",.word x,.eq]

def empty (x : String) (t : Tokens) : Option Tokens := do
  take [.lb,.rb,.semi] (← binding x t)

def label (x : String) (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← LiteralMethod.Read.text (← binding x t)
  pure (v,← take [.semi] t)

def symbol (name description : String) (t : Tokens) : Option Tokens := do
  take [.word "Symbol",.lp,.str (ascii description),.rp,.semi] (← binding name t)

def list (name sym prop index : String) (t : Tokens) : Option Tokens := do
  take [.lb,.word sym,.comma,.str (ascii prop),.comma,.str (ascii index),.rb,.semi]
    (← binding name t)

def join (first last : String) (t : Tokens) : Option Tokens := do
  let t ← binding "ownKeysResult" t
  take [.lb,.word "...",.word first,.comma,.word "...",.word last,.rb,.semi] t

def push (x : String) := take [.word x,.dot,.word "push",.lp,.word "key",.rp,.semi]

def trap (x : String) := take [.word x,.colon,.word "function",.lp,.word "_target",.comma,
    .word "key",.rp,.lc]

def fullReport (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "isEnumerable",.eq,.word "enumerableKeys",.dot,
    .word "indexOf",.lp,.word "key",.rp,.word "!==",.minus,.number 1,.semi] t
  let t ← take [.lc,.word "value",.colon,.word "VALUE_GOPD",.comma,.word "writable",.colon,
    .word "false",.comma] (← arrowless t)
  let t ← take [.word "enumerable",.colon,.word "isEnumerable",.comma,
    .word "configurable",.colon,.word "true",.rc,.semi,.rc,.comma] t
  let t ← push "getKeys" (← trap "get" t)
  take [.word "VALUE_GET",.semi] (← arrowless t)

def install (complete : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc] (← binding "proxy" t)
  let t ← push "getOwnKeys" (← trap "getOwnPropertyDescriptor" t)
  let t ← if complete then fullReport t else pure t
  let t ← take [.rc,.comma,.word "ownKeys",.colon,.word "function",.lp,.rp,.lc] t
  take [.word "ownKeysResult",.semi,.rc,.comma,.rc,.rp,.semi] (← arrowless t)

def compare (observed expected : String) := take [.word "assert",.dot,.word "compareArray",
    .lp,.word observed,.comma,.word expected,.rp,.semi]

def compareFirst := compare "getOwnKeys" "ownKeysResult"

def verify (owner : String) (tag : Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take [.word "verifyProperty",.lp,.word owner,.comma,tag,.comma,.lc,
    .word "value",.colon,.word "VALUE_GET",.comma,.word "writable",.colon,.word "true",.comma] t
  take [.word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,
    .word "true",.rc,.rp,.semi] t

def early (t : Tokens) : Option Tokens := do
  let t ← binding "result" t
  let t ← take [.lc,.lb,.word "enumerableSymbol",.rb,.colon,.word "VALUE_LITERAL",.comma,
    .word "enumerableString",.colon,.word "VALUE_LITERAL",.comma] t
  take [.lb,.number 1,.rb,.colon,.word "VALUE_LITERAL",.comma,.word "...",.word "proxy",.rc,.semi] t

def enumerable (spread : Bool) (t : Tokens) : Option Program := do
  let (original,t) ← if spread then label "VALUE_LITERAL" t else some ([],t)
  let (report,t) ← label "VALUE_GOPD" t
  let (actual,t) ← label "VALUE_GET" t
  let t ← symbol "dontEnumSymbol" "dont_enum_symbol" t
  let t ← symbol "enumerableSymbol" "enumerable_symbol" t
  let t ← list "dontEnumKeys" "dontEnumSymbol" "dontEnumString" "0" t
  let t ← list "enumerableKeys" "enumerableSymbol" "enumerableString" "1" t
  let t ← join "dontEnumKeys" "enumerableKeys" t
  let t ← install true (← empty "getKeys" (← empty "getOwnKeys" t))
  let t ← if spread then early t else
    take [.word "var",.lc,.word "...",.word "rest",.rc,.eq,.word "proxy",.semi] t
  let t ← compare "getKeys" "enumerableKeys" (← compareFirst t)
  let owner := if spread then "result" else "rest"
  let t ← verify owner (.word "enumerableSymbol") t
  let t ← verify owner (.str (ascii "enumerableString")) t
  let t ← verify owner (.str (ascii "1")) t
  whole ⟨if spread then .spreadEnumerable else .restEnumerable,original,report,actual⟩ t

def excluded (t : Tokens) : Option Program := do
  let t ← symbol "excludedSymbol" "excluded_symbol" t
  let t ← symbol "includedSymbol" "included_symbol" t
  let t ← list "excludedKeys" "excludedSymbol" "excludedString" "0" t
  let t ← list "includedKeys" "includedSymbol" "includedString" "1" t
  let t ← join "excludedKeys" "includedKeys" t
  let t ← install false (← empty "getOwnKeys" t)
  let t ← take [.word "var",.lc,.lb,.word "excludedSymbol",.rb,.colon,.word "_",.comma,
    .word "excludedString",.comma,.number 0,.colon,.word "excludedIndex",.comma] t
  let t ← take [.word "...",.word "rest",.rc,.eq,.word "proxy",.semi] t
  whole {form := .restExcluded} (← compare "getOwnKeys" "includedKeys" t)

def existing (t : Tokens) : Option Program := do
  let t ← take [.word "Symbol",.lp,.rp,.semi] (← binding "sym" t)
  let t ← list "ownKeysResult" "sym" "foo" "0" (← empty "getOwnKeys" t)
  let t ← install false t
  let t ← take [.lp,.lc,.lb,.word "sym",.rb,.colon,.number 0,.comma,.word "foo",.colon,.number 0,.comma] t
  let t ← take [.lb,.number 0,.rb,.colon,.number 0,.comma,.word "...",.word "proxy",.rc,.rp,.semi] t
  whole {form := .spreadExisting} (← compareFirst t)

def ordering (t : Tokens) : Option Program := do
  let t ← binding "ownKeysResult" (← empty "getOwnKeys" t)
  let t ← take [.lb,.word "Symbol",.lp,.rp,.comma,.str (ascii "foo"),.comma,.str (ascii "0"),.rb,.semi] t
  let t ← install false t
  match t with
  | ⟨.word "let",_⟩::t =>
    let t ← take [.lc,.word "...",.word "$",.rc,.eq,.word "proxy",.semi] t
    whole {form := .restOrder} (← compareFirst t)
  | _ =>
    let t ← take [.lp,.lc,.word "...",.word "proxy",.rc,.rp,.semi] t
    whole {form := .spreadOrder} (← compareFirst t)

end Read

def parse (t : Tokens) : Option Program :=
  match t with
  | ⟨.word "var",_⟩::⟨.word "VALUE_LITERAL",_⟩::_ => Read.enumerable true t
  | ⟨.word "var",_⟩::⟨.word "VALUE_GOPD",_⟩::_ => Read.enumerable false t
  | ⟨.word "var",_⟩::⟨.word "excludedSymbol",_⟩::_ => Read.excluded t
  | ⟨.word "var",_⟩::⟨.word "sym",_⟩::_ => Read.existing t
  | ⟨.word "var",_⟩::⟨.word "getOwnKeys",_⟩::_ => Read.ordering t
  | _ => none

end JsProof.Test262.LiteralCopy
