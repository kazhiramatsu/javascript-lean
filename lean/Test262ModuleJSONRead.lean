import Test262ModuleJSONSyntax

/-!
ECMA-262 (2025) §§13.3.10.2, 16.2.2. Check the attributes in both
import syntaxes, with exactly one type key. A namespace is not the
default value. Consume every assertion operand, the complete property
descriptor, the import callback and both branches of the terminal then.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open GeneratorMeta (ascii)
open Objects
namespace Read

def close : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def assertion (ts : Tokens) : Option (Action × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (x,t) ← term t
    let (y,t) ← term (← take [.comma] t)
    return (.same x y,← close t)
  let t ← take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] ts
  let (p,t) ← path t
  return (.array p,← close (← take [.rp] t))

def property (ts : Tokens) : Option (Action × Tokens) := do
  let (p,t) ← path (← take [.word "verifyProperty",.lp] ts)
  let ⟨.str name,_⟩::t ← take [.comma] t | none
  let (v,t) ← literal (← take [.comma,.lc,.word "value",.colon] t)
  let (w,t) ← boolean (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  return (.verify p (.string name) ⟨v,w,e,c⟩,← take [.rc,.rp,.semi] t)

def assignment : Reader Action
  | ⟨.word x,_⟩::⟨.dot,_⟩::⟨.word k,_⟩::⟨.eq,_⟩::t => do
    if x == "globalThis" then
      let ⟨.word y,_⟩::t := t | none
      guard (Realm.available k && localName y)
      return (.save k y,← take [.semi] t)
    guard (localName x && k != "__proto__" && k != "length")
    let (d,t) ← literal t
    return (.write x k d,← take [.semi] t)
  | _ => none

def name : Reader String
  | ⟨.str text,_⟩::t => do
    let file ← Modules.Parse.ascii text
    guard (decide (Modules.fileFormat file = some .json))
    return (file,t)
  | _ => none

def typed (ts : Tokens) : Option Tokens := do
  let ([("type","json")],t) ← Modules.Parse.fields (ts.length+1) [] (← take [.lc] ts) | none
  return t

def clause : Reader Modules.ImportKind
  | ⟨.word x,_⟩::t => do
    guard (localName x)
    return (.named "default" x,t)
  | ⟨.lc,_⟩::⟨.word "default",_⟩::⟨.word "as",_⟩::⟨.word x,_⟩::⟨.rc,_⟩::t => do
    guard (localName x)
    return (.named "default" x,t)
  | ⟨.star,_⟩::⟨.word "as",_⟩::⟨.word x,_⟩::t => do
    guard (localName x)
    return (.namespaceObject x,t)
  | _ => none

def useModule : Reader Use
  | ⟨.str text,_⟩::t => do
    let file ← Modules.Parse.ascii text
    guard (decide (Modules.fileFormat file = some .javascript))
    return (⟨⟨file,.javascript,false⟩,.effect⟩,← take [.semi] t)
  | ts => do
    let (kind,t) ← clause ts
    let (file,t) ← name (← take [.word "from"] t)
    let t ← typed (← take [.word "with"] t)
    return (⟨⟨file,.json,false⟩,kind⟩,← take [.semi] t)

def imports : Nat → Reader (List Use)
  | 0,_ => none
  | _+1,t@(⟨.word "import",_⟩::⟨.lp,_⟩::_) => some ([],t)
  | n+1,⟨.word "import",_⟩::t => do
    let (u,t) ← useModule t
    let (us,t) ← imports n t
    return (u::us,t)
  | _+1,t => some ([],t)

def callback (ts : Tokens) : Option Handler := do
  let (file,t) ← name (← take [.word "import",.lp] ts)
  let t ← typed (← take [.comma,.lc,.word "with",.colon] t)
  let ⟨.word param,_⟩::t ← take [.rc,.rp,.dot,.word "then",.lp,.word "function",.lp] t | none
  guard (localName param)
  let (a,t) ← assertion (← take [.rp,.lc] t)
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t | none
  return ⟨file,param,a⟩

def body (m : Mode) : Nat → Tokens → Option (List Action × Option Handler)
  | _,[] => some ([],none)
  | 0,_::_ => none
  | k+1,t => do
    if m == .asynchronous then
      if let some f := callback t then return ([],some f)
    let (a,t) ← assertion t <|> assignment t <|> (if m == .property then property t else none)
    let (xs,cb) ← body m k t
    return (a::xs,cb)

def program (mode : Mode) (f : Modules.File) : Option Program := do
  guard (decide (Modules.fileFormat f.name = some .javascript))
  let .ok ts := ObjectBox.lexAll f.source | none
  let (us,t) ← imports (ts.length+1) ts
  let (xs,cb) ← body mode t.length t
  let p := Program.mk f.name us xs cb
  guard (Modules.admissible p.record)
  return p

end Read

end JsProof.Test262.ModuleJSON
