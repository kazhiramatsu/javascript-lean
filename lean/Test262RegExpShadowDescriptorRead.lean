import Test262RegExpShadowDescriptorModel
import Test262RegExpShadowRead
import Test262RegExpResultProbeLiteral

/-! Preserve lexical binding identities and the precise location of
the mutating helper. Before it only ordinary observations are allowed.
The later statements use RegExpShadow's grammar with plain literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpShadowDescriptor
open Objects
open Values (Text Number)
open StringScripts (World)
open RegExpShadow (Statement Context Original original Executed execute)
open RegExpResultProbe (Flags VerifiedAt verify)
open Assignments (ascii)

open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpUnicodeScan.lexAll

def statement (rx result : String) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "undefined" ::
    .comma :: .word target :: .dot :: .word "groups" :: .rp :: .semi :: more => do
    guard (target = result)
    return (.check (.property (.array RegExpUnit.groupsKey) .undef),more)
  | t => RegExpShadow.Parser.statement rx result t

def before (rx result : String) : Nat → Tokens → Option (List Statement × Flags × Tokens)
  | _,.word "verifyProperty" :: tail => do
    let ((k,f),t) ← RegExpResultProbe.assertion result (.word "verifyProperty"::tail)
    guard (k = ascii "groups")
    return ([],f,t)
  | n+1,t => do
    let (.check q,tail) ← statement rx result t | none
    let (rows,f,last) ← before rx result n tail
    return (.check q::rows,f,last)
  | _,_ => none

def after (rx result : String) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | n+1,t => do
    let (op,tail) ← statement rx result t
    if let .shared install := op then guard install.inherited.isNone
    return op :: (← after rx result n tail)
  | _,_ => none

-- The helpers execute in the same global environment. Reserve their
-- internal underscore names as well as the public checker functions.
def safeBinding (name : String) :=
  !(bytes name).head?.any (· == '_') &&
  !["INFINITY","assert","compareArray","Test262Error","formatIdentityFreeValue",
    "formatSimpleValue","isNegativeZero","isPrimitive","isConfigurable","isEnumerable",
    "isSameValue","isWritable","verifyProperty","verifyCallableProperty",
    "verifyAccessorProperty","verifyEqualTo","verifyWritable","verifyNotWritable",
    "verifyEnumerable","verifyNotEnumerable","verifyConfigurable","verifyNotConfigurable",
    "verifyPrimordialProperty","verifyPrimordialCallableProperty",
    "verifyPrimordialAccessorProperty"].contains name

def read (ts : Tokens) : Option Program := do
  let (b,t) ← RegExpShadow.Parser.source ts
  let .literal rx := b.source | none
  let ((result,s),t) ← RegExpShadow.Parser.init b t
  guard (safeBinding b.rx && safeBinding result)
  let (xs,f,tail) ← before b.rx result t.length t
  return ⟨rx,s,xs,f,← after b.rx result tail.length tail⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpShadow.Parser.permission ts)
  read (ts.map (·.kind))

end JsProof.Test262.RegExpShadowDescriptor
