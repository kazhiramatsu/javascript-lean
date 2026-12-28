import Test262BoundSurfaceRun
import Test262BoundInvocationFunction

/-! Ordinary fresh data keys are separate from intrinsic names.
A restricted key can be queried by hasOwnProperty or by a required
TypeError, and never by the ordinary assignment parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.BoundSurface
open BoundInvocation (Reader Input scalar identifier distinct parameters)
open Values (Text Datum)
open Assignments (ascii)
open Objects.BoundProperties (Restricted)

def plain (k : Text) :=
  DescriptorScripts.functionKey k && k != ascii "prototype"

def visible (k : Text) :=
  plain k || k == ascii "length" || k == ascii "name" || k == ascii "prototype"

def ownQuery (k : Text) :=
  visible k || k == ascii "caller" || k == ascii "arguments"

def sourcePrefix : Reader (String × List String)
  | .word "function" :: .word fn :: .lp :: xs => do
    let (params,.lc :: .rc :: rest) ← parameters 32 xs | none
    return ((fn,params),rest)
  | .word "var" :: .word fn :: .eq :: .word "function" :: .lp :: xs => do
    let (params,.lc :: .rc :: .semi :: rest) ← parameters 32 xs | none
    return ((fn,params),rest)
  | _ => none

def receiverDecl : Reader (Option String)
  | .word "var" :: .word x :: .eq :: .lc :: .rc :: .semi :: ts => some (some x,ts)
  | ts => some (none,ts)

def earlier : Reader (Option BoundInvocation.Field)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word x :: .eq :: ts => do
    guard (plain (ascii x))
    let (d,.semi :: rest) ← scalar ts | none
    return (some ⟨ascii x,d⟩,rest)
  | ts => some (none,ts)

def receiver (alias : Option String) : Reader Source
  | .lc :: .rc :: rest => do
    guard alias.isNone
    return (.anonymous,rest)
  | .word "null" :: rest => do
    guard alias.isNone
    return (.nullish,rest)
  | .word id :: rest => do
    guard (alias == some id)
    return (.alias id,rest)
  | _ => none

def boundArgs (alias : Option String) : Reader (Source × List Datum)
  | .rp :: rest => do
    guard alias.isNone
    return ((.omitted,[]),rest)
  | xs => do
    let (r,tail) ← receiver alias xs
    match tail with
    | .rp :: rest => return ((r,[]),rest)
    | .comma :: more =>
      let (vs,rest) ← BoundInvocation.values 128 more
      return ((r,vs),rest)
    | _ => none

def declaration (ts : Input) : Option (Declaration × Input) := do
  let ((fn,params),xs) ← sourcePrefix ts
  let (alias,more) ← receiverDecl xs
  let (early,.word "var" :: .word name :: .eq :: .word actual :: .dot :: .word "bind" ::
    .lp :: args) ← earlier more | none
  guard (actual == fn && distinct (fn :: name :: (params ++ alias.toList)))
  let ((r,vs),.semi :: tail) ← boundArgs alias args | none
  return (⟨fn,params,r,early,name,vs⟩,tail)

def site (id : String) : Reader Site
  | .word "Function" :: .dot :: .word "prototype" :: ts => some (.inherited,ts)
  | .word x :: ts => do
    guard (id == x)
    return (.wrapper,ts)
  | _ => none

def fieldValue : Reader Cell
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: ts => do
    let (v,.semi :: .rc :: rest) ← scalar ts | none
    return (.getter v,rest)
  | .word "set" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .rc :: rest =>
    some (.setter,rest)
  | .word "value" :: .colon :: ts => do
    let (d,tail) ← scalar ts
    return (.data d,tail)
  | .word name :: .colon :: ts => do
    let (.flag v,tail) ← scalar ts | none
    let init ← match name with
      | "configurable" => some Cell.configurable
      | "enumerable" => some Cell.enumerable
      | "writable" => some Cell.writable
      | _ => none
    return (init v,tail)
  | _ => none

def fields : Nat → Reader (List Cell)
  | _,.rc :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (field,tail) ← fieldValue ts
    match tail with
    | .rc :: rest => return ([field],rest)
    | .comma :: xs =>
      let (fs,rest) ← fields n xs
      return (field :: fs,rest)
    | _ => none

def probe (id : String) : Reader Query
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
    .dot :: .word "call" :: .lp :: .word x :: .rp :: rest => do
    guard (id == x)
    return (.tag,rest)
  | .word "Object" :: .dot :: .word method :: .lp :: .word x :: .rp :: rest => do
    guard (id == x)
    let q ← match method with
      | "getPrototypeOf" => some Query.parent
      | "isExtensible" => some Query.extensible
      | _ => none
    return (q,rest)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word "isPrototypeOf" ::
    .lp :: .word x :: .rp :: rest => do
    guard (id == x)
    return (.linked,rest)
  | .word "Function" :: .dot :: .word "prototype" :: rest => some (.prototype,rest)
  | .word "typeof" :: .lp :: .word x :: .dot :: .word k :: .rp :: rest => do
    guard (id == x && visible (ascii k))
    return (.fieldType (ascii k),rest)
  | .word "typeof" :: .lp :: .word x :: .rp :: rest => do
    guard (id == x)
    return (.wrapperType,rest)
  | .word x :: .dot :: .word "hasOwnProperty" :: .lp :: .str k :: .rp :: rest => do
    guard (id == x && ownQuery k)
    return (.has k,rest)
  | .word x :: .dot :: .word k :: rest => do
    guard (id == x && visible (ascii k))
    return (.field (ascii k),rest)
  | ts => do
    if let some (d,tail) := scalar ts then return (.constant d,tail)
    let .word x :: tail := ts | none
    guard (identifier x)
    return (.saved x,tail)

end JsProof.Test262.BoundSurface
