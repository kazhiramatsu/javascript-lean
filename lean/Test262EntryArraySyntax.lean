import Test262EntryArrayRun

/-! Only closed initializers are accepted. Local keys cannot mask a
global name, an array binding, or the result. A thrown getter or setter
is an explicit blocker even in a script expecting an exception. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open DescriptorScripts.Parser (Reader Tokens)
open DescriptorScripts (localName)
open Assignments (ascii)

def fresh : List String → Bool
  | [] => true
  | x::xs => localName x && !xs.contains x && fresh xs

def closeObject : Tokens → Option Tokens
  | .comma :: .rc :: rest | .rc :: rest => some rest
  | _ => none

def forbiddenBody : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .text _ :: .rp :: .semi :: .rc :: rest => some rest
  | _ => none

def poisonable (name : Values.Text) :=
  DescriptorScripts.ordinaryName name && DescriptorScripts.freshField name &&
    (Objects.Key.string name).arrayIndex.isNone &&
    !["next","return","done","value","writable","enumerable","configurable","get","set",
      "length"].any (fun s => decide (name = ascii s))

def setup : Reader Init
  | .word "var" :: .word x :: .gt :: .word "Symbol" :: .lp :: .rp :: .semi :: more =>
    some (.symbol x,more)
  | .word "var" :: .word x :: .gt :: .lc :: .lb :: .word "Symbol" :: .dot ::
    .word "toPrimitive" :: .rb :: .colon :: .word "function" :: .lp :: .word hint ::
    .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual ::
    .comma :: .text expected :: .rp :: .semi :: .word "return" :: .text result ::
    .semi :: .rc :: tail => do
    guard (localName hint && hint == actual)
    let .semi :: rest ← closeObject tail | none
    return (.hint x expected result,rest)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Object" :: .dot ::
    .word "prototype" :: .comma :: .text key :: .comma :: .lc :: .word "get" ::
    .colon :: getter => do
    guard (poisonable key)
    let .comma :: .word "set" :: .colon :: setter ← forbiddenBody getter | none
    let .rp :: .semi :: rest ← closeObject (← forbiddenBody setter) | none
    return (.poison key,rest)
  | ts => some (.plain,ts)

def keyTerm (init : Init) : Reader V
  | .text key :: rest => some (.primitive (.text key),rest)
  | .word x :: rest => do
    guard (decide (init.variableName = some x))
    return (← init.key,rest)
  | _ => none

def valueTerm : Reader V
  | .text text :: rest => some (.primitive (.text text),rest)
  | .decimal n :: rest => do
    guard (decide (n ≤ 9007199254740991))
    return (.primitive (.number (.ofNat n)),rest)
  | .word "undefined" :: rest => some (.primitive .undef,rest)
  | .word "null" :: rest => some (.primitive .null,rest)
  | _ => none

def entry (init : Init) : Reader Entry
  | .lb :: ts => do
    let (k,.comma :: more) ← keyTerm init ts | none
    let (v,.rb :: rest) ← valueTerm more | none
    return (.pair k v,rest)
  | .word "new" :: .word "String" :: .lp :: .text units :: .rp :: more
  | .word "Object" :: .lp :: .text units :: .rp :: more => some (.wrapped units,more)
  | .text units :: more => some (.primitive units,more)
  | _ => none

def fields (init : Init) : Nat → Reader (List Entry)
  | 0,_ => none
  | _+1,.rb :: more => some ([],more)
  | fuel+1,ts => do
    let (item,next) ← entry init ts
    match next with
    | .rb :: more => return ([item],more)
    | .comma :: rest =>
      let (items,more) ← fields init fuel rest
      return (item::items,more)
    | _ => none

def array (init : Init) : Reader (List Entry)
  | .lb :: rest => fields init (rest.length+1) rest
  | _ => none

def binding (init : Init) : Reader (Option (String × List Entry))
  | .word "var" :: .word x :: .gt :: .lb :: ts => do
    let (xs,.semi :: more) ← fields init (ts.length+1) ts | none
    return (some (x,xs),more)
  | ts => some (none,ts)

def argument (init : Init) : Option (String × List Entry) → Reader (List Entry)
  | some (x,xs),.word y :: more => do
    guard (x == y)
    return (xs,more)
  | none,ts => array init ts
  | _,_ => none

def strings : Reader (List Values.Text)
  | .rb :: more => some ([],more)
  | .text x :: .rb :: more => some ([x],more)
  | .text x :: .comma :: ts => do
    let (xs,more) ← strings ts
    return (x::xs,more)
  | _ => none

def member (init : Init) : Reader Objects.Key
  | .dot :: .word x :: more => do
    guard (DescriptorScripts.ordinaryName (ascii x))
    return (.string (ascii x),more)
  | .lb :: .text x :: .rb :: more => do
    guard (DescriptorScripts.ordinaryName x)
    return (.string x,more)
  | .lb :: .word x :: .rb :: more => do
    let .symbol y := init | none
    guard (x == y)
    return (.symbol userSymbol,more)
  | _ => none

end JsProof.Test262.EntryArray
