import Test262StringMatchCreationRun

/-! The capture and return variants use the same fixed symbol. Lexical
names are resolved before the observations. The receiver's conversion
method is separate from the installed matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringMatchCreation.Parser
open TypedArrayBrands (Tokens Reader)
open StringHook.Parser (tick empty fresh)
open Values (Text)
open Objects.Strings.MatchCreation (Input)

inductive Names where
  | output (result : String)
  | argument (receiver observed source : String)

structure Context where
  mode : Mode
  counter : String
  names : Names

def pattern : Reader Input
  | .word "null" :: xs => some (.null,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | _ => none

def counter : Reader String
  | .word "var" :: .word name :: .gt :: .decimal 0 :: .semi :: tail => some (name,tail)
  | _ => none

def install : Tokens → Option Tokens
  | .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot ::
      .word "matchAll" :: .rb :: .gt :: .word "function" :: .lp :: xs => some xs
  | _ => none

def returning (ts : Tokens) : Option (Context × Tokens) := do
  let (calls,rest) ← counter ts
  let (obj,more) ← empty rest
  guard (fresh [calls,obj])
  let .rp :: .lc :: xs ← install more | none
  let .word "return" :: .word result :: .semi :: .rc :: .semi :: tail ← tick calls xs | none
  guard (obj = result)
  return (⟨.returning,calls,.output obj⟩,tail)

def method (calls src : String) : Reader String
  | .word "var" :: .word name :: .gt :: .lc :: .lb :: .word "Symbol" :: .dot ::
      .word "toPrimitive" :: .rb :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let .word "return" :: .word result :: .semi :: .rc :: .rc :: .semi :: tail ←
      tick calls xs | none
    guard (src = result)
    return (name,tail)
  | _ => none

def capturing : Reader Context
  | .word "var" :: .word prior :: .gt :: xs => do
    let (rx,.semi :: rest) ← StringFlags.Parser.token xs | none
    let (calls,.word "var" :: .word saved :: .semi :: more) ← counter rest | none
    let (obj,.word "var" :: .word source :: .gt :: .text s :: .semi :: start) ←
      empty more | none
    let (receiver,after) ← method calls source start
    let .word arg :: .rp :: .lc :: .word target :: .gt :: .word value :: .semi ::
        .rc :: .semi :: tail ← install after | none
    guard (fresh [prior,calls,saved,obj,source,receiver,arg])
    guard (target = saved ∧ value = arg)
    return (⟨.capturing rx s,calls,.argument receiver saved source⟩,tail)
  | _ => none

end JsProof.Test262.StringMatchCreation.Parser
