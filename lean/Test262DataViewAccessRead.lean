import Test262DataViewAccessSyntax

/-! Pure complete data descriptors for propertyHelper.js. Three
literal attributes are required. If present, the value is checked
independently against the selected intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewAccess
open TypedArrayBrands

namespace Parser

private structure Fields where
  value : Option Properties.Expected := none
  writable : Option Bool := none
  configurable : Option Bool := none
  enumerable : Option Bool := none

private def boolean : Lex.Kind → Option Bool
  | .word "true" => some true
  | .word "false" => some false
  | _ => none

private def literal : Lex.Kind → Option Properties.Expected
  | .decimal n => if n ≤ 2^53 then some (.number n) else none
  | .text s => some (.text s)
  | _ => none

private def put (f : Fields) (key : String) (v : Lex.Kind) : Option Fields := do
  match key with
  | "value" =>
    guard f.value.isNone
    return {f with value := some (← literal v)}
  | "writable" =>
    guard f.writable.isNone
    return {f with writable := some (← boolean v)}
  | "configurable" =>
    guard f.configurable.isNone
    return {f with configurable := some (← boolean v)}
  | "enumerable" =>
    guard f.enumerable.isNone
    return {f with enumerable := some (← boolean v)}
  | _ => none

private def fields : Nat → Fields → Tokens → Option Claims
  | _,f,[.rc,.rp,.semi] => do
    return ⟨f.value,← f.writable,← f.enumerable,← f.configurable⟩
  | n+1,f,.word key :: .colon :: v :: xs => do
    let updated ← put f key v
    match xs with
    | .comma :: rest => fields n updated rest
    | .rc :: _ => fields n updated xs
    | _ => none
  | _,_,_ => none

def metadata (target : DataViewBrand.Target) (ts : Tokens) : Option Program := do
  let (.named prop,.comma :: .lc :: rest) ← TypedArrayBrands.Parser.key ts | none
  guard (prop = "length" ∨ prop = "name")
  return .metadata target prop (← fields 4 {} rest)

def primordial : Tokens → Option Program
  | .word "verifyPrimordialProperty" :: .lp :: .word "DataView" :: .dot ::
    .word "prototype" :: .dot :: .word key :: .comma :: xs => do
    metadata (.method (← DataViewTable.lookup key)) xs
  | _ => none

def tag : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "DataView" :: .dot ::
    .word "prototype" :: .lb :: .word "Symbol" :: .dot :: .word "toStringTag" ::
    .rb :: .comma :: .text text :: xs => do
    let .word "verifyProperty" :: .lp :: .word "DataView" :: .dot ::
      .word "prototype" :: .comma :: .word "Symbol" :: .dot :: .word "toStringTag" ::
      .comma :: .lc :: rest ← AccessorScripts.Parser.endAssertion xs | none
    return .tag text (← fields 4 {} rest)
  | _ => none

end Parser
end JsProof.Test262.DataViewAccess
