import Test262RegExpPrototypeSurfaceCall
import Test262RegExpArrowScan

/-! Closed string concatenations, two feature guards, an own-key
comparison, local getter checks and three slot-requiring methods.
The unused toSource branch is parsed with its original binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeSurface
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)
open RegExpPrototypeForeign

structure Program where
  list : Text
  legacy : Text
  extra : Text
  checks : List (Text × Values.Datum)
  display : Text
  pattern : Text
  flags : Text
  probe : Text
  argument : Text
  deriving Repr, Lean.ToExpr

def constant : Reader Text
  | .text a :: .sign false :: ts => do
    let (s,tail) ← constant ts
    return (a ++ s,tail)
  | .text a :: .semi :: ts => some (a,ts)
  | _ => none

def features (names : String) : Reader (Text × Text)
  | .word "if" :: .lp :: .word "Object" :: .dot :: .word "prototype" :: .dot ::
    .word "toSource" :: .rp :: .lc :: .word dest :: .gt :: .text left ::
    .sign false :: .word ref :: .semi :: .rc :: rest => do
    guard (dest = names ∧ ref = names)
    let .word "if" :: .lp :: .word "Symbol" :: .dot :: .word "matchAll" :: .rp :: .lc ::
      .word assign :: .word "+=" :: .text right :: .semi :: .rc :: tail := rest | none
    guard (assign = names)
    return ((left,right),tail)
  | _ => none

def keys (t names : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "Reflect" :: .dot ::
    .word "ownKeys" :: .lp :: .word source :: .rp :: .dot :: .word "map" :: .lp ::
    .word "String" :: .rp :: rest => do
    guard (source = t)
    let .dot :: .word "sort" :: .lp :: .rp :: .comma :: .word other :: .dot ::
        .word "split" :: .lp :: .text sep :: .rp :: .dot :: .word "sort" :: .lp ::
        .rp :: .rp :: .semi :: tail := rest | none
    guard (other = names ∧ sep = [44])
    return tail
  | _ => none

def declaration (t : String) : Reader (String × String)
  | .word "function" :: .word f :: .lp :: .word param :: .rp :: .lc ::
    .word "return" :: .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" ::
    .lp :: .word which :: .comma :: .word arg :: .rp :: .dot :: .word "get" ::
    .dot :: .word "call" :: .lp :: .word recv :: .rp :: .semi :: .rc :: tail => do
    guard (which = t ∧ arg = param ∧ recv = t)
    return ((f,param),tail)
  | _ => none

def checks (fn t : String) (rev : List (Text × Values.Datum)) :
    Reader (List (Text × Values.Datum) × Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .dot :: .word "toString" :: .lp :: .rp :: .comma :: .text s :: .rp :: .semi :: tail => do
    guard (x = t)
    return ((rev.reverse,s),tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .lp :: .text name :: .rp :: .comma :: value :: .rp :: .semi :: tail => do
    guard (x = fn)
    match value with
    | .text s => checks fn t ((name,.text s) :: rev) tail
    | .word "undefined" => checks fn t ((name,.undef) :: rev) tail
    | _ => none
  | _ => none

def throwing (t method : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .lp :: .rp :: .word "=>" :: .word recv :: .dot :: .word m :: .lp :: ts => do
    guard (recv = t ∧ m = method)
    return ts
  | _ => none

def distinct : List String → Bool
  | [] => true
  | s :: ss => Realm.scriptIdentifier s && !ss.contains s && distinct ss

def body : Tokens → Option Program
  | .word "const" :: .word t :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
    .semi :: .word "let" :: .word props :: .gt :: ts => do
    let (list,ts) ← constant ts
    let ((legacy,extra),ts) ← features props ts
    let ((fn,x),ts) ← declaration t (← keys t props ts)
    guard (distinct [t,props,fn,x])
    let ((read,shown),ts) ← checks fn t [] ts
    guard (!read.isEmpty)
    let .text p :: .comma :: .text f :: .rp :: .rp :: .semi :: ts ← throwing t "compile" ts | none
    let .text arg :: .rp :: .rp :: .semi :: ts ← throwing t "test" ts | none
    let [.text subject,.rp,.rp,.semi] ← throwing t "exec" ts | none
    return ⟨list,legacy,extra,read,shown,p,f,arg,subject⟩
  | _ => none

abbrev lexAll := RegExpArrowScan.lexAll
def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  body (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPrototypeSurface
