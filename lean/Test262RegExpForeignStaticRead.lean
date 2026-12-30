import Test262RegExpForeignStaticEscape
import Test262AsyncFromSyncSyntax
import Test262GlobalNames

/-! Bind each getter, its receiver and the realm of the expected
exception separately. The strings given to escape must be the same
lexical binding. Reject extra statements, aliases and host calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForeignStatic
open Objects
open RegExpPrototypeForeign
open StringScripts (World State)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)

abbrev lexAll := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def binding (decl : String) (used : List String) : Reader String
  | ⟨.word mode,_⟩ :: ⟨.word name,_⟩ :: ⟨.eq,_⟩ :: rest => do
    guard (decl == mode && Realm.scriptIdentifier name && !used.contains name)
    return (name,rest)
  | _ => none

def realm (decl : String) (used : List String) : Reader String := fun ts => do
  let (name,t) ← binding decl used ts
  return (name,← take [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,
    .word "global",.semi] t)

def close : Tokens → Option Tokens
  | ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: t
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: t => some t
  | _ => none

def home := [Lexeme.word "RegExp",.dot,.word "prototype"]

def getter (used : List String) (receiver : List Lexeme) : Reader String := fun ts => do
  let (name,t) ← binding "var" used ts
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t
  let ⟨.str k,_⟩ :: t ← take [.comma] (← take receiver t) | none
  guard (k == GeneratorMeta.ascii "source")
  return (name,← take [.rp,.dot,.word "get",.semi] t)

def thrown (foreign getterName : String) (receiver : List Lexeme) : Reader Side := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (side,t) ← match t with
    | ⟨.word "TypeError",_⟩ :: t => some (Side.home,t)
    | ⟨.word side,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "TypeError",_⟩ :: t =>
      if side == foreign then some (Side.guest,t) else none
    | _ => none
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word getterName,.dot,.word "call",.lp] t
  return (side,← close (← take [.rp,.semi,.rc] (← take receiver t)))

def source (ts : Tokens) : Option Program := do
  let (g,t) ← getter [] home ts
  let (foreign,t) ← realm "var" [g] t
  let (proto,t) ← binding "var" [g,foreign] t
  let t ← take home (← take [.word foreign,.dot] t)
  let (q,t) ← getter [g,foreign,proto] [.word proto] (← take [.semi] t)
  let (a,t) ← thrown foreign g [.word proto] t
  let (b,[]) ← thrown foreign q home t | none
  return .source a b

def escape (ts : Tokens) : Option Program := do
  let (input,⟨.str s,_⟩ :: ⟨.semi,_⟩ :: t) ← binding "const" [] ts | none
  let (foreign,t) ← realm "const" [input] t
  let ⟨.str ty,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word foreign,.dot,.word "RegExp",.dot,.word "escape",.comma] t | none
  let (res,t) ← binding "const" [input,foreign] (← close t)
  let t ← take [.word foreign,.dot,.word "RegExp",.dot,.word "escape",.dot,.word "call",
    .lp,.word "RegExp",.comma,.word input,.rp,.semi,.word "assert",.dot] t
  let (same,t) ← match t with
    | ⟨.word "sameValue",_⟩ :: t => some (true,t)
    | ⟨.word "notSameValue",_⟩ :: t => some (false,t)
    | _ => none
  let t ← take [.lp,.word res,.comma,.word "RegExp",.dot,.word "escape",.lp,
    .word input,.rp] t
  let [] ← close t | none
  return .escape s ty same

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩ :: _ => source ts
  | _ => escape ts

end JsProof.Test262.RegExpForeignStatic
