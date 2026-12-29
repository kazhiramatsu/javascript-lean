import Test262EnumerateOwnFlagRun
import Test262ProtoRealmTerms

/-!
Only literal arguments and assertion messages. The three var bindings
are distinct, writes are restricted to the flag and no root can be
rebound by a declaration (including that of the for-in key).
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateOwnFlag
open Values
open Assignments (ascii)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take name word Reader)

abbrev lexAll := ProtoRealm.lexAll

def localName (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name ts
  guard (x != "assert" && x != "Object" && x != "__proto__")
  return (x,t)

def text : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def endAssert (ts : Tokens) : Option Tokens := do
  let t := match ts with
    | ⟨.comma,_⟩::⟨.str _,_⟩::t => t
    | t => t
  take [.rp,.semi] t

def attr : Reader Attr
  | ⟨.word "value",_⟩::⟨.colon,_⟩::⟨.number n,_⟩::t => do
    guard (n < 9007199254740992)
    return (.value n,t)
  | ⟨.word "enumerable",_⟩::⟨.colon,_⟩::⟨.word "true",_⟩::t => some (.enumerable true,t)
  | ⟨.word "enumerable",_⟩::⟨.colon,_⟩::⟨.word "false",_⟩::t => some (.enumerable false,t)
  | _ => none

def readDef (x : String) : Reader Definition
  | ⟨.word "defineProperty",_⟩::t => do
    let (k,t) ← text (← take [.lp,.word x,.comma] t)
    let (d,t) ← attr (← take [.comma,.lc] t)
    return (⟨false,k,d⟩,← take [.rc,.rp,.semi] t)
  | ⟨.word "defineProperties",_⟩::t => do
    let (k,t) ← word (← take [.lp,.word x,.comma,.lc] t)
    guard (k != "__proto__")
    let (d,t) ← attr (← take [.colon,.lc] t)
    return (⟨true,ascii k,d⟩,← take [.rc,.rc,.rp,.semi] t)
  | _ => none

def readFlag : Reader (Option String)
  -- This profile loads only assert.js and sta.js. The wider Realm
  -- reserves isEnumerable for propertyHelper.js, which is absent here.
  | ⟨.word "var",_⟩::⟨.word "isEnumerable",_⟩::t => do
    return (some "isEnumerable",← take [.eq,.word "false",.semi] t)
  | ⟨.word "var",_⟩::t => do
    let (flag,t) ← localName t
    return (some flag,← take [.eq,.word "false",.semi] t)
  | t => some (none,t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  let (d,t) ← readDef x (← take [.eq,.lc,.rc,.semi,.word "Object",.dot] t)
  let (flag,t) ← readFlag t
  let (k,t) ← localName (← take [.word "for",.lp,.word "var"] t)
  guard (x != k)
  let t ← take [.word "in",.word x,.rp,.lc,.word "if",.lp,
    .word x,.dot,.word "hasOwnProperty",.lp,.word k,.rp] t
  match flag with
  | none =>
    let (q,t) ← text (← take [.rp,.lc,.word "assert",.dot,.word "notSameValue",.lp,.word k,.comma] t)
    let [] ← take [.rc,.rc] (← endAssert t) | none
    return ⟨d,q,.avoid⟩
  | some f =>
    guard (x != f && k != f)
    let (q,t) ← text (← take [.both,.word k,.same] t)
    let (a,t) ← text (← take [.rp,.lc,.word f,.eq,.word "true",.semi,.rc,.rc,.word "assert",.lp,
      .word x,.dot,.word "hasOwnProperty",.lp] t)
    let t ← take [.word "assert",.lp] (← endAssert (← take [.rp] t))
    let (b,t) := match take [.bang] t with
      | some t => (false,t)
      | none => (true,t)
    let [] ← endAssert (← take [.word f] t) | none
    return ⟨d,q,.mark a b⟩

end JsProof.Test262.EnumerateOwnFlag
