import Test262DataViewDirectSyntax

/-! One complete list of declarations, assignments, calls and assertions.
Arguments must be inert expressions. A conversion method may return
a scalar or throw a freshly allocated Test262Error. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewDirect
open Objects DataViews
open DataViewRange.Parser (localId arg)
open TypedArrayBrands (Reader Tokens)

namespace Parser

def base : Reader Base
  | .word "new" :: .word name :: .lp :: xs => do
    guard (name = "ArrayBuffer" ∨ name = "SharedArrayBuffer")
    let (size,xs) ← TypedArrayBrands.Parser.size xs
    return (.buffer (name == "SharedArrayBuffer") size,xs)
  | .lb :: .rb :: xs => some (.array,xs)
  | .lc :: .rc :: xs => some (.plain,xs)
  | xs => do
    let (a,xs) ← DataViewBytes.Parser.atom xs
    return (.atom a,xs)

def argument : Reader (Option DataViewBytes.Atom)
  | .comma :: xs => do
    let (a,xs) ← DataViewBytes.Parser.atom xs
    return (some a,xs)
  | xs => some (none,xs)

def request (ts : Tokens) : Option (Request × Tokens) := do
  let (ctor,xs) := match ts with | .word "new" :: xs => (true,xs) | _ => (false,ts)
  let .word "DataView" :: .lp :: xs := xs | none
  let (b,xs) ← base xs
  let (offset,xs) ← argument xs
  let (length,.rp :: xs) ← argument xs | none
  return (⟨ctor,b,offset,length⟩,xs)

def init : Reader Init
  | .word "new" :: .word "Int8Array" :: .lp :: .rp :: xs => some (.int8,xs)
  | ts => do
    if let some ((key,.arg (.literal ret)),xs) := DataViewBytes.Parser.returning ts then
      let method ← match key with
        | .valueOf => some DataViewRange.Hook.valueOf
        | .toString => some DataViewRange.Hook.toString
        | .toPrimitive => none
      return (.method method ret,xs)
    if let .lc :: .word name :: xs := ts then
      let (.poisoned key,xs) ← DataViewRange.Parser.poisoned name xs | none
      return (.poison key,xs)
    let (value,xs) ← base ts
    return (.base value,xs)

def assignment (name : String) (fresh : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  guard (localId name)
  if let some (r,.semi :: xs) := request ts then return (.view name fresh r,xs)
  let (v,.semi :: xs) ← init ts | none
  if let .method .. := v then guard fresh
  return (.bind name fresh v,xs)

def error : Reader Thrown
  | .word "Test262Error" :: xs => some (.test,xs)
  | .word "TypeError" :: xs => some (.type,xs)
  | .word "RangeError" :: xs => some (.range,xs)
  | _ => none

def closure : Reader Request
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (r,.semi :: .rc :: xs) ← request xs | none
    return (r,xs)
  | _ => none

def check : Reader Check
  | .word "typeof" :: .word "DataView" :: xs => some (.typeOf,xs)
  | .word "Object" :: .dot :: .word "isExtensible" :: .lp :: .word "DataView" :: .rp :: xs =>
    some (.extensible,xs)
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word name :: .rp :: xs => do
    if name = "DataView" then return (.intrinsicParent,xs)
    guard (localId name)
    return (.parent name,xs)
  | .word name :: .dot :: .word key :: xs => do
    guard (localId name)
    if key = "constructor" then return (.inherited name,xs)
    return (.slot name (← DataViewTable.accessor (.named key)),xs)
  | _ => none

def expected : Reader Expected
  | .word "DataView" :: .dot :: .word "prototype" :: xs => some (.prototype,xs)
  | .word "DataView" :: xs => some (.constructor,xs)
  | .word "Function" :: .dot :: .word "prototype" :: xs => some (.functionProto,xs)
  | xs => do
    let (v,xs) ← arg xs
    return (.value v,xs)

def single : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (err,.comma :: xs) ← error xs | none
    let (r,xs) ← closure xs
    return (.abrupt err r,← AccessorScripts.Parser.endAssertion xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (what,.comma :: xs) ← check xs | none
    let (result,xs) ← expected xs
    return (.check what result,← AccessorScripts.Parser.endAssertion xs)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (localId name)
    return (.bind name true .empty,xs)
  | .word "var" :: .word name :: .gt :: xs => assignment name true xs
  | .word name :: .gt :: xs => assignment name false xs
  | _ => none

def statements : Nat → Tokens → Option Program
  | _, [] => some []
  | 0, _ => none
  | n+1, .word "var" :: .word name :: .comma :: .word other :: .semi :: xs => do
    guard (localId name && localId other)
    return .bind name true .empty :: .bind other true .empty :: (← statements n xs)
  | n+1, xs => do
    let (item,rest) ← single xs
    return item :: (← statements n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.statements ts.length (ts.map Lex.Token.kind)
  guard (p.any direct && p.any observes)
  return p

end JsProof.Test262.DataViewDirect
