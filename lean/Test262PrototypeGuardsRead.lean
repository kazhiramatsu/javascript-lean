import Test262PrototypeGuardsTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.PrototypeGuards
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)

def ownTest (ctor : String) (ts : Input) : Option Bool := do
  let (expected,rest) ← match ts with
    | .bang :: .lp :: xs => some (true,xs)
    | .lp :: xs => some (false,xs)
    | _ => none
  let [.str _,.rp,.semi,.rc] ← consume [.word ctor,.dot,.word "hasOwnProperty",.lp,
    .str (Assignments.ascii "prototype"),.rp,.rp,.rp,.lc,
    .word "throw",.word "new",.word "Test262Error",.lp] rest | none
  return expected

def locked (ctor : String) (ts : Input) : Option Program := do
  let .word status :: more ← consume [.comma,.str (Assignments.ascii "prototype"),.rp,.semi,
    .word "try",.lc,.word "assert",.dot,.word "sameValue",.lp,.word "delete",
    .word ctor,.dot,.word "prototype",.comma] ts | none
  let (x,body) ← caught (← PrototypeGlobals.finish more)
  let test ← consume [.word "assert",.lp,.word x,.word "instanceof",.word "TypeError"] body
  let .rc :: .word "if" :: .lp :: rest ← PrototypeGlobals.finish test | none
  return .locked (← owner ctor) (← bool status) (← ownTest ctor rest)

def enumeration : Reader (Owner × Bool)
  | .bang :: .word x :: ts => do return ((← owner x,false),ts)
  | .word x :: ts => do return ((← owner x,true),ts)
  | _ => none

def Owner.name : Owner → String
  | .object => "Object"
  | .function => "Function"

def counting (ts : Input) : Option Program := do
  let ((c,visible),rest) ← enumeration ts
  let next ← consume [.dot,.word "propertyIsEnumerable",.lp,
    .str (Assignments.ascii "prototype"),.rp] rest
  let .word "var" :: .word counter :: .eq :: .number start :: .semi ::
    .word "for" :: .lp :: .word "var" :: .word id :: .word "in" :: tail ←
      PrototypeGlobals.finish next | none
  guard (BoundInvocation.distinct [counter,id])
  let .number finish :: endTokens ← consume [.word c.name,.rp,.lc,.word "if",.lp,.word id,
    .same,.str (Assignments.ascii "prototype"),.rp,.lc,.word counter,.increment,.semi,.rc,
    .rc,.word "assert",.dot,.word "sameValue",.lp,.word counter,.comma] tail | none
  let [] ← PrototypeGlobals.finish endTokens | none
  return .hidden c visible start finish

def decode : Input → Option Program
  | .word "verifyProperty" :: .lp :: .word "Function" :: .dot :: .word "prototype" ::
    .comma :: .str k :: .comma :: ts => do
    return .metadata (← field k) (← details ts)
  | .word "var" :: .word alias :: .eq :: .word ctor :: .dot :: .word "prototype" ::
    .semi :: ts => readonly alias ctor ts
  | .word "verifyNotConfigurable" :: .lp :: .word ctor :: ts => locked ctor ts
  | .word "assert" :: .lp :: ts => counting ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.PrototypeGuards
