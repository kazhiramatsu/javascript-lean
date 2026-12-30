import Test262RegExpSplitInheritedRun

/-! Read the descriptor flow, two let initializers and the later
reassignment. All identifiers are checked against both bindings.
The inherited data value may only be the empty string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitInherited
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpModifier (createRx Entered entered Decoded)
open RegExpItems (objId)
open RegExpGroupView (checkArray ComparedTo compared)
open TopLevel (Env)
open RegExpLexicalMatch (Local localValue local_iff Initialized stored)
open StringMatchIterator (ctor builtinExec)
abbrev lexAll := RegExpArrowScan.lexAll

def prefixMove : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Object" ::
    .dot :: .word "prototype" :: .comma :: .text f :: .comma :: .word "Object" ::
    .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
    .word "prototype" :: .comma :: .text g :: .rp :: .rp :: .semi :: .word "delete" ::
    .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "flags" :: .semi :: ts => do
    guard (f = Assignments.ascii "flags" ∧ g = f)
    return ts
  | _ => none

def safe (bound : List String) (name : String) :=
  Realm.scriptIdentifier name && !bound.contains name &&
    !["assert","arguments","eval","undefined","Object","RegExp","Symbol"].contains name

def simple : Text → Bool
  | [n] => 97 ≤ n && n ≤ 122 || 65 ≤ n && n ≤ 90 || 48 ≤ n && n ≤ 57
  | _ => false

def decl : Reader (String × String × Text)
  | .word "let" :: .word n :: .gt :: .word raw :: .semi ::
    .word "let" :: .word d :: .gt :: ts => do
    guard (safe ["NaN","Infinity","let"] n && safe ["NaN","Infinity","let",n] d)
    let p ← RegExpModifier.spelling raw
    guard (simple p.pattern && p.code == [105])
    return ((n,d,p.pattern),ts)
  | _ => none

def change : Reader String
  | .word "delete" :: .word "Object" :: .dot :: .word "prototype" :: .dot ::
    .word "flags" :: .semi :: .word "Object" :: .dot :: .word "prototype" ::
    .dot :: .word "flags" :: .gt :: .text [] :: .semi :: .word d :: .gt :: ts =>
    some (d,ts)
  | _ => none

def call (n d : String) : Reader Call
  | .word recv :: .lb :: .word "Symbol" :: .dot :: .word "split" :: .rb ::
    .lp :: .text s :: .rp :: .semi :: .word "assert" :: .dot :: .word "compareArray" ::
    .lp :: .word dest :: .comma :: .lb :: ts => do
    guard (recv = n ∧ dest = d)
    let (xs,.rp :: .semi :: tail) ← RegExpTextSeparator.Parser.elements 64 ts | none
    return (⟨s,xs⟩,tail)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ts ← prefixMove (ts.map Lex.Token.kind)
  let ((n,d,pattern),ts) ← decl ts
  let (before,ts) ← call n d ts
  let (v,ts) ← change ts
  guard (v = d)
  let (after,[]) ← call n d ts | none
  return ⟨n,d,pattern,before,after⟩

end JsProof.Test262.RegExpSplitInherited
