import Test262RegExpSymbolCallRows

/-! Restrict the script to fresh, distinct var bindings. Each method
reference must select the same intrinsic as its descriptor request. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpProtocol.Parser (kind computed)

def fresh (bound : List String) (n : String) :=
  safe (["globalThis","Math","Array","NaN","Infinity","JSON"] ++ bound) n

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def property : Reader (RegExpProtocol.Kind × String)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot ::
    .word sym :: .rb :: .dot :: .word field :: .comma :: tail => do
    return ((← kind sym,field),tail)
  | _ => none

def descriptor (k : RegExpProtocol.Kind) : Reader String
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
    .word "prototype" :: .comma :: .word "Symbol" :: .dot :: .word sym ::
    .rp :: .semi :: ts => do
    guard (kind sym = some k)
    guard (fresh [] name)
    return (name,ts)
  | _ => none

def flag (desc label : String) : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word d :: .dot :: .word attr :: .comma :: .word want :: .rp :: .semi :: ts => do
    guard (d = desc ∧ attr = label)
    return (← boolean want,ts)
  | _ => none

structure Intro where
  kind : RegExpProtocol.Kind
  desc : String
  title : Text
  size : Nat
  configurable : Bool
  enumerable : Bool
  writable : Bool

def introBlock (ts : Tokens) : Option (Intro × Tokens) := do
  let ((k,"name"),.text title :: .rp :: .semi :: ts) ← property ts | none
  let ((also,"length"),.decimal size :: .rp :: .semi :: ts) ← property ts | none
  guard (also = k ∧ size ≤ ArraySearch.limit)
  let (desc,ts) ← descriptor k ts
  let (c,ts) ← flag desc "configurable" ts
  let (e,ts) ← flag desc "enumerable" ts
  let (w,ts) ← flag desc "writable" ts
  return (⟨k,desc,title,size,c,e,w⟩,ts)

def Intro.complete (x : Intro) (rx ans : String) : Option Header := do
  guard (fresh [x.desc] rx && fresh [rx,x.desc] ans)
  return ⟨x.kind,⟨x.desc,rx,ans⟩,x.title,x.size,x.configurable,x.enumerable,x.writable⟩

def declaration (first : Bool) : Tokens → Option Tokens
  | .word "var" :: ts => if first then some ts else none
  | ts => if first then none else some ts

def receiver (k : RegExpProtocol.Kind) (first : Bool) (ts : Tokens) :
    Option ((String × String × String) × Tokens) := do
  let .word rx :: .gt :: .word raw :: .semi :: ts ← declaration first ts | none
  let .word ans :: .gt :: .word self :: ts ← declaration first ts | none
  guard (self = rx)
  return ((rx,ans,raw),← computed k ts)

def args : RegExpProtocol.Kind → Reader Input
  | .search,.lp :: .text s :: .rp :: .semi :: ts => some (.search s,ts)
  | .matches,.lp :: .text s :: .rp :: .semi :: ts => some (.find s,ts)
  | .replace,.lp :: .text s :: .comma :: .text t :: .rp :: .semi :: ts =>
    some (.replace s t,ts)
  | _,_ => none

end JsProof.Test262.RegExpSymbolCall
