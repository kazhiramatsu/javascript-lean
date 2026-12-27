import Test262DataViewAccessRead

/-! A complete Script in the projection. Accessor-specific helpers
must address the very property whose descriptor was extracted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewAccess
open TypedArrayBrands

namespace Parser

def helper (kind : String) (g : Objects.DataViews.Getter) : Tokens → Option Tokens
  | .word fn :: .lp :: .word "DataView" :: .dot :: .word "prototype" :: .comma ::
    .text k :: .rp :: .semi :: rest => do
    guard (fn = kind ∧ k = Assignments.ascii (DataViewTable.accessorKey g))
    return rest
  | _ => none

def descriptor (name : String) (g : Objects.DataViews.Getter) : Tokens → Option Program
  | .word "verifyProperty" :: .lp :: .word obj :: .dot :: .word "get" :: .comma :: rest => do
    guard (obj = name)
    metadata (.getter g) rest
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj ::
    .dot :: .word "set" :: .comma :: .word value :: rest => do
    guard (obj = name ∧ (value = "undefined" ∨ value = "null"))
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word object :: .dot :: .word "get" :: .comma :: .text ty :: xs ←
        AccessorScripts.Parser.endAssertion rest | none
    guard (object = name)
    let tail ← helper "verifyNotEnumerable" g (← AccessorScripts.Parser.endAssertion xs)
    let [] ← helper "verifyConfigurable" g tail | none
    return .inspect g (value == "undefined") ty
  | _ => none

def declared (ts : Tokens) : Option Program := do
  let (.bind name init,rest) ← TypedArrayBrands.Parser.statement ts | none
  guard (DataViewRange.Parser.localId name)
  if let .descriptor ⟨"DataView",true⟩ key false := init then
    return ← descriptor name (← DataViewTable.accessor key) rest
  let target ← DataViewBrand.Parser.target init
  if let .getter g := target then
    if let some p := invocation (some (name,g)) rest then return p
  fresh name target rest

def program : Tokens → Option Program
  | ts@(.word "assert" :: .dot :: .word "throws" :: _) => invocation none ts
  | ts@(.word "assert" :: _) => tag ts
  | ts@(.word "verifyPrimordialProperty" :: _) => primordial ts
  | ts => declared ts

end Parser

def parse (ts : Lex.Tokens) : Option Program := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.DataViewAccess
