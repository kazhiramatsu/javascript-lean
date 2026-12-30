import Test262IntlDurationTemporalSyntax
import ObjectIntlDurationAccessor

/-!
Read both forms of the comparison and the accessor-poisoning loop. Bind each use to the named operand. The throw line restriction applies even in the getter that the slot branch never calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open PromiseMethod (take)

namespace Read

def formatter : List Lexeme :=
  [.word "var",.word "formatter",.eq,.word "new",.word "Intl",.dot,.word "DurationFormat",
    .lp,.rp,.semi]

def call (parts : Bool) (name arg : String) : List Lexeme :=
  [.word "var",.word name,.eq,.word "formatter",.dot,
    .word (if parts then "formatToParts" else "format"),.lp,.word arg,.rp,.semi]

def compare (parts : Bool) (arg : Option String) : List Lexeme :=
  if parts then [.word "assertSameParts",.lp,.word "actual",.comma,.word "expected",.rp,.semi]
  else [.word "assert",.dot,.word "sameValue",.lp,.word "actual",.comma,.word "expected"] ++
    (match arg with | none => [] | some name => [.comma,.word ("#" ++ name)]) ++ [.rp,.semi]

-- The helper selects the comparison, not the method. Both array loops
-- deliberately call format even in the presence of assertSameParts.
def batch (parts : Bool) (ts : Tokens) : Option Command := do
  let t ← take [.word "var",.word "durations",.eq,.lb] ts
  let ⟨.lc,_⟩::⟨.word name,_⟩::_ := t | none
  let isText := name == "string"
  let (items,t) ← rows isText 8 t
  let t ← take [.semi] t
  let t ← take formatter t
  let t ← take [.word "for",.lp,.word "var",.lc,.word name,.comma,.word "durationLike",.rc,
    .word "of",.word "durations",.rp,.lc] t
  let t ← take (call false "expected" "durationLike") t
  let t ← take (call false "actual" name) t
  let [⟨.rc,_⟩] ← take (compare parts (some name)) t | none
  return .compare isText items

def durationProto : List Lexeme :=
  [.word "Temporal",.dot,.word "Duration",.dot,.word "prototype",.comma,.word "prop"]

def properties : List Lexeme :=
  Intl.Duration.Render.Helper.table.flatMap fun k => [.str (ascii k.name),.comma]

def taint (parts : Bool) (ts : Tokens) : Option Command := do
  let t ← take [.word "var",.word "duration",.eq] ts
  let (args,t) ← temporal t
  let t ← take [.semi] t
  let t ← take formatter t
  let t ← take (call parts "expected" "duration") t
  let t ← take [.word "for",.lp,.word "var",.word "prop",.word "of",.lb] t
  let t ← take properties t
  let t ← take [.rb,.rp,.lc,.word "var",.word "desc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp] t
  let t ← take durationProto t
  let t ← take [.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "desc",
    .comma,.word "undefined",.comma,.str (ascii "Descriptor not found: "),.plus,.word "prop",
    .rp,.semi,.word "Object",.dot,.word "defineProperty",.lp] t
  let t ← take durationProto t
  let ⟨.word "new",false⟩::t ← take [.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw"] t | none
  let t ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi,.rc] t
  let t ← take (call parts "actual" "duration") t
  let [] ← take (compare parts none) t | none
  return .rewrite args

end Read

def parse (ts : Tokens) : Option Program := do
  let prefixTokens := Read.helper ts
  let parts := prefixTokens.isSome
  let t := prefixTokens.getD ts
  return ⟨parts,← (Read.batch parts t <|> Read.taint parts t)⟩

end JsProof.Test262.IntlDurationTemporal
