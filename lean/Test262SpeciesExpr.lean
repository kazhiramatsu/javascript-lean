import Test262SpeciesRun

/-! Simple closures either have no parameters or one formal used as an
identity or an unused length argument. Names that could intercept a host,
intrinsic, or assertion binding are excluded by the shared realm policy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.SpeciesScripts.Parser
open Objects

def name (s : String) := JsProof.Test262.Realm.scriptIdentifier s

theorem not_reserved {s : String} (ok : name s = true) : JsProof.Test262.Realm.scriptNames.contains s = false :=
  JsProof.Test262.Realm.not_global ok

private def indexZero : Tokens → Option Tokens
  | .decimal 0 :: xs => some xs
  | .text s :: xs => do
    guard (s == Assignments.ascii "0")
    return xs
  | _ => none

private def field : Reader Layout
  | .word "writable" :: .colon :: .word "true" :: xs => some (.writable,xs)
  | .word "set" :: .colon :: .word "function" :: .lp :: .word arg :: .rp ::
      .lc :: .rc :: xs => do
    guard (name arg)
    return (.setter,xs)
  | _ => none

private def endField : Tokens → Option Tokens
  | .rc :: .rp :: .semi :: .rc :: tail
  | .comma :: .rc :: .rp :: .semi :: .rc :: tail => some tail
  | _ => none

private def block : Reader Body
  | .word "this" :: .dot :: .word "length" :: .gt :: .decimal 0 :: .semi ::
      .word "Object" :: .dot :: .word "preventExtensions" :: .lp :: .word "this" ::
      .rp :: .semi :: .rc :: tail => some (.block .closed,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "this" ::
      .comma :: xs => do
    let .comma :: .lc :: attrs ← indexZero xs | none
    let (layout,.comma :: .word "configurable" :: .colon :: .word "false" :: rest) ← field attrs | none
    return (.block layout,← endField rest)
  | _ => none

private def code (param : Option String) : Reader Body
  | .rc :: tail => some (.empty,tail)
  | .word "return" :: .word "true" :: .semi :: .rc :: tail => some (.pass,tail)
  | .word "return" :: .word id :: .semi :: .rc :: tail => do
    guard (param == some id)
    return (.identity,tail)
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp ::
      .semi :: .rc :: tail => some (.signal,tail)
  | .word id :: .word "+=" :: .decimal n :: .semi :: .rc :: tail => do
    guard (name id && param != some id && n ≤ 1)
    return (.add id n,tail)
  | xs => block xs

private def routine : Reader Initializer
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (body,tail) ← code none xs
    return (.routine 0 body,tail)
  | .word "function" :: .lp :: .word id :: .rp :: .lc :: xs => do
    guard (name id)
    let (body,tail) ← code (some id) xs
    return (.routine 1 body,tail)
  | _ => none

private def objectLiteral : Reader Initializer
  | .rc :: tail => some (.record none,tail)
  | .word "length" :: .colon :: .decimal n :: .rc :: tail => do
    guard (n ≤ ArraySearch.limit)
    return (.record (some n),tail)
  | .word "get" :: .colon :: xs => do
    let (.routine 0 body,.rc :: tail) ← routine xs | none
    return (.descriptor body,tail)
  | _ => none

private def items : Nat → Reader (List Scalar)
  | _, .rb :: tail => some ([],tail)
  | 0,_ => none
  | n+1,xs => do
    let (s,more) ← SearchScripts.Parser.scalar xs
    match more with
    | .rb :: tail => return ([s],tail)
    | .comma :: rest =>
      let (ss,tail) ← items n rest
      return (s :: ss,tail)
    | _ => none

def atom : Reader Initializer
  | .word "function" :: xs => routine (.word "function" :: xs)
  | .lb :: .lb :: xs => do
    let (values,.rb :: tail) ← items xs.length xs | none
    return (.array values true,tail)
  | .lb :: xs => do
    let (values,tail) ← items xs.length xs
    return (.array values false,tail)
  | .lc :: xs => objectLiteral xs
  | xs => do
    if let some (s,tail) := SearchScripts.Parser.scalar xs then return (.scalar s,tail)
    let .word id :: tail := xs | none
    guard (name id)
    return (.named id,tail)

def initialValue : Reader Initializer
  | .word "$262" :: .dot :: .word "createRealm" :: .lp :: .rp :: .dot ::
      .word "global" :: .dot :: .word which :: tail => do
    guard (which == "Array" || which == "Object")
    return (.foreign (which == "Array"),tail)
  | .word "Proxy" :: .dot :: .word "revocable" :: .lp :: .lb :: .rb :: .comma ::
      .lc :: .rc :: .rp :: tail => some (.revocable,tail)
  | .word "new" :: .word "Proxy" :: .lp :: .word "new" :: .word "Proxy" ::
      .lp :: .word id :: .comma :: .lc :: .rc :: .rp :: .comma :: .lc :: .rc :: .rp :: tail => do
    guard (name id)
    return (.forward id,tail)
  | xs => atom xs

def reference : Reader Reference
  | .word "Array" :: tail => some (.hostArray,tail)
  | .word id :: .dot :: .word "proxy" :: tail => do
    guard (name id)
    return (.proxy id,tail)
  | .word id :: .dot :: .word "constructor" :: tail => do
    guard (name id)
    return (.ctor id,tail)
  | .word id :: tail => do
    guard (name id)
    return (.name id,tail)
  | _ => none

end JsProof.Test262.SpeciesScripts.Parser
