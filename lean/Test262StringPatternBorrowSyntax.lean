import Test262StringPatternBorrowRun
import Test262StringPatternCursorRead

/-! The transfer target and the borrowed property must agree. All
receiver and saved expression names are bound once. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPatternBorrow.Parser
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe primitive)
open StringPatternValues (Field)

structure Scope where
  self : String
  saved : Option String
  method : Method

def method : String → Option Method
  | "match" => some (.pattern .matching)
  | "search" => some (.pattern .search)
  | "replace" => some .replace
  | _ => none

def loan : Reader Method
  | .dot::.word dst::.gt::.word "String"::.dot::.word "prototype"::.dot::.word src::.semi::t => do
    guard (dst == src)
    return (← method src,t)
  | _ => none

def position (rx : String) : Reader (Option Nat)
  | .word id::.dot::.word "lastIndex"::.gt::.decimal n::.semi::t => do
    guard (id == rx && n ≤ 65535)
    return (some n,t)
  | t => some (none,t)

def numeric (t : Tokens) : Option ((Scope × Input) × Tokens) := do
  let ((rx,pat),t) ← StringPatternCursor.pattern t
  let (pos,.word "var"::.word id::.gt::.decimal n::.semi::.word "Number"::.dot::
      .word "prototype"::t) ← position rx t | none
  guard (safe rx && safe id && rx != id && n < 10^20)
  let (m,t) ← loan t
  guard (m == .pattern .matching)
  return ((⟨id,some rx,m⟩,.number pat pos n),t)

def flag : Reader Bool
  | .word "true"::t => some (true,t)
  | .word "false"::t => some (false,t)
  | _ => none

def box : Reader Box
  | .word "Boolean"::.semi::t => some (.boolean,t)
  | .word "Object"::.lp::t => do
    let (b,.rp::.semi::t) ← flag t | none
    return (.object b,t)
  | _ => none

def boxed : Reader (Scope × Input)
  | .word "var"::.word id::.gt::.word "new"::t => do
    let (b,.word dst::t) ← box t | none
    guard (safe id && id == dst)
    let (m,t) ← loan t
    return ((⟨id,none,m⟩,.box b),t)
  | _ => none

def boolean : Reader Argument
  | .word "function"::.lp::.rp::.lc::.word "return"::t => do
    let (b,.semi::.rc::.lp::.rp::t) ← flag t | none
    return (.bool b true,t)
  | t => do
    let (b,t) ← flag t
    return (.bool b false,t)

def args (n : Scope) : Reader Arguments := fun ts => do
  if let some rx := n.saved then
    let .word id::t := ts | none
    guard (id == rx)
    return (.pattern .saved,t)
  match n.method with
  | .pattern _ =>
    let (a,t) ← boolean ts
    return (.pattern a,t)
  | .replace =>
    let (d,.comma::t) ← primitive ts | none
    let (e,t) ← primitive t
    return (.replace d e,t)

def invoked (n : Scope) : Reader (Arguments × Option Field)
  | .word id::.dot::.word fn::.lp::t => do
    guard (n.self == id && n.method.name == fn)
    let (a,.rp::ts) ← args n t | none
    if n.method == .pattern .matching then
      let (k,t) ← StringPatternFields.field none ts
      return ((a,some k),t)
    return ((a,none),ts)
  | _ => none

end JsProof.Test262.StringPatternBorrow.Parser
