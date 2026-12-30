import Test262FunctionClassThrowEval

/-! The outer Script grammar binds C once and tracks the only legal
foreign TypeError alias. No dynamic global names are synthesized. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)

abbrev lexAll := StringLiteralScan.lexAll

structure Program where
  route : Route
  construct : Bool
  expected : Fault
  deriving Lean.ToExpr

def more : Tokens → Option (List Text × Tokens)
  | .rp :: .semi :: ts => some ([],ts)
  | .sign false :: .text s :: ts => do
    let (xs,tail) ← more ts
    return (s::xs,tail)
  | _ => none

def pieces : Tokens → Option (Pieces × Tokens)
  | .lp :: .text s :: ts => do
    let (xs,rest) ← more ts
    return (⟨s,xs⟩,rest)
  | _ => none

def setup : Tokens → Option (Route × Tokens)
  | .word "class" :: .word "C" :: .lc :: .rc :: ts =>
    some (.declaration,ts)
  | .word "const" :: .word "realm" :: .gt :: .word "$262" :: .dot ::
    .word "createRealm" :: .lp :: .rp :: .semi :: .word "const" ::
    .word "C" :: .gt :: .word "realm" :: .dot :: .word "global" :: .dot ::
    .word "eval" :: ts => do
    let (src,.word "const" :: .word "TE" :: .gt :: .word "realm" :: .dot ::
      .word "global" :: .dot :: .word "TypeError" :: .semi :: xs) ← pieces ts | none
    return (.eval src true,xs)
  | .word "var" :: .word "C" :: .gt :: .word "$262" :: .dot ::
    .word "createRealm" :: .lp :: .rp :: .dot :: .word "global" :: .dot ::
    .word "eval" :: ts => do
    let (src,xs) ← pieces ts
    return (.eval src false,xs)
  | _ => none

def expected (route : Route) : String → Option Fault
  | "TypeError" => some ⟨.caller,.typeError⟩
  | "ReferenceError" => some ⟨.caller,.referenceError⟩
  | "TE" => match route with
    | .eval _ true => some ⟨.other,.typeError⟩
    | _ => none
  | _ => none

def invoke : Tokens → Option Bool
  | [.word "C",.lp,.rp,.semi,.rc,.rp,.semi] => some false
  | [.word "new",.word "C",.lp,.rp,.semi,.rc,.rp,.semi] => some true
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (route,.word "assert" :: .dot :: .word "throws" :: .lp :: .word tag :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: rest) ← setup (ts.map Lex.Token.kind) | none
  let some form := route.resolve | none
  let construct ← invoke rest
  match form,construct with
  | .implicit _, false | .derived .., true => return ⟨route,construct,← expected route tag⟩
  | _,_ => none

end JsProof.Test262.FunctionClassThrow
