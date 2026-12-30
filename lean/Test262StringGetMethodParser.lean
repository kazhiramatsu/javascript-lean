import Test262StringGetMethodRun

/-! A non-empty dense list, the maker and the optional expected array.
The two method identities have to agree with the computed key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings
open TypedArrayBrands (Reader Tokens)

namespace Parser

structure Factory where
  name : String
  method : Method
  query : Text

def factory : Reader Factory
  | .word "function" :: .word name :: .lp :: .word arg :: .rp :: .lc ::
      .word "return" :: .lc :: .lb :: .word "Symbol" :: .dot :: .word which :: .rb ::
      .colon :: .word copy :: .comma :: .word "toString" :: .lp :: .rp :: .lc ::
      .word "return" :: .text q :: .semi :: .rc :: .rc :: .semi :: .rc :: ts => do
    guard (SpeciesMeta.safe name && SpeciesMeta.safe arg && arg == copy)
    let m ← RegExpReceiver.methods.find? fun k => (RegExpReceiver.member k).name == which
    return (⟨name,m,q⟩,ts)
  | _ => none

def deep (f : Factory) : Reader (Option (String × Deep)) := fun ts => do
  if f.method != .matching then return (none,ts)
  let .word "var" :: .word name :: .gt :: .lb :: .text cell :: .rb :: .semi ::
    .word a :: .dot :: .word "index" :: .gt :: .decimal i :: .semi ::
    .word b :: .dot :: .word "input" :: .gt :: .text s :: .semi ::
    .word c :: .dot :: .word "groups" :: .gt :: .word "undefined" :: .semi :: rest := ts | none
  guard (SpeciesMeta.safe name && f.name != name && a == name && b == name && c == name &&
    decide (i ≤ 2^53))
  return (some (name,⟨cell,i,s⟩),rest)

def item : Reader Element
  | .lc :: .rc :: ts => some (.blank,ts)
  | .lb :: .rb :: ts => some (.empty,ts)
  | ts => do
    let (x,rest) ← RegExpReceiver.item ts
    return (.scalar x,rest)

def list : Nat → List Element → Reader (List Element)
  | 0,_,_ => none
  | n+1,rev,ts => do
    let (x,t) ← item ts
    match t with
    | .rb :: u => return ((x :: rev).reverse,u)
    | .comma :: u => list n (x :: rev) u
    | _ => none

def texts : Nat → List Text → Reader (List Text)
  | _+1,rev,.text x :: .rb :: u => some ((x :: rev).reverse,u)
  | n+1,rev,.text x :: .comma :: u => texts n (x :: rev) u
  | _,_,_ => none

def loop (f : Factory) (ref : Option (String × Deep)) : Reader (String × List Element)
  | .word "for" :: .lp :: .word "let" :: .word binder :: .word "of" :: .lb :: ts => do
    guard (SpeciesMeta.safe binder && binder != f.name && ref.map Prod.fst != some binder)
    let (vs,.rp :: .lc :: .word "assert" :: .dot :: rest) ← list 12 [] ts | none
    return ((binder,vs),rest)
  | _ => none

def invocation (f : Factory) (binder : String) : Reader Text
  | .text s :: .dot :: .word method :: .lp :: .word name :: .lp :: .word x :: .rp :: ts => do
    guard (name == f.name && method == (RegExpReceiver.member f.method).name && x == binder)
    return (s,ts)
  | _ => none

end Parser

end JsProof.Test262.StringGetMethod
