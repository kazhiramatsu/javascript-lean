import Test262RegExpUnicodeFlagRun

/-! Ordinary flag overrides can supply a value or create a writable
property. An object in a subsequent assignment is necessarily fresh.
Calls and assignments always refer to the sole receiver binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpUnicodeFlag.Parser
open Objects.RegExpFlags (Flag)
open TypedArrayBrands (Reader Tokens)
open RegExpProtocol.Parser (operand computed assertion)
open BoxedMethod.Parser (literal)

def flag : Values.Text → Option Flag := fun s =>
  if Flag.unicode.key = .string s then some .unicode
  else if Flag.sets.key = .string s then some .sets
  else none

def init : Reader Initial
  | .word "writable" :: .colon :: .word "true" :: xs => some (.writable true,xs)
  | .word "writable" :: .colon :: .word "false" :: xs => some (.writable false,xs)
  | .word "value" :: .colon :: xs => do
    let (d,tail) ← literal xs
    return (.value d,tail)
  | _ => none

def descriptor (name : String) : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word ref ::
      .comma :: .text k :: .comma :: .lc :: xs => do
    guard (name = ref)
    let (d,.rc :: .rp :: .semi :: tail) ← init xs | none
    return (.define (← flag k) d,tail)
  | _ => none

def rhs : Reader Input
  | .lc :: .rc :: tail => some (.object,tail)
  | ts => do
    let (a,tail) ← operand none ts
    return (.atom a,tail)

def assignTo (name : String) : Reader Statement
  | .word ref :: .dot :: .word k :: .gt :: xs => do
    guard (ref = name)
    let f ← flag (Assignments.ascii k)
    let (a,.semi :: tail) ← rhs xs | none
    return (.assign f a,tail)
  | _ => none

def observe (name : String) : Reader Statement
  | .word "assert" :: .dot :: .word method :: .lp :: .word ref :: xs => do
    guard (name = ref)
    if let some tail := computed .matches xs then
      let .lp :: .text s :: .rp :: .comma :: rest := tail | none
      let (e,rest) ← assertion method rest
      return (.observe .hit s e,rest)
    let .lp :: .text s :: .comma :: .text r :: .rp :: .comma :: rest ← computed .replace xs | none
    let (e,rest) ← assertion method rest
    return (.observe (.replace r) s e,rest)
  | _ => none

end JsProof.Test262.RegExpUnicodeFlag.Parser
