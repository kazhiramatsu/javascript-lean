import Test262TypedRABOriginSyntax

/-!
The helper's receiver test guards a separate iterator and a dense
BigInt array construction. The offset test decides the actual arity.
The variable targetIsResizable selects the *fixed* allocation when true.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat)
open TypedRABOrigin (Edit Parts)

abbrev Tokens := Lex.Tokens
abbrev lexAll := TypedRABOrigin.lexAll

namespace Read
open TypedRABOrigin.Read (pair source)

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "SetNumOrBigInt",.lp,.word "target",
    .comma,.word "source",.comma,.word "offset",.rp,.lc,.word "if",.lp,
    .word "IsBigIntTypedArray",.lp,.word "target",.rp,.rp,.lc] t
  let t ← take [.word "const",.word "bigIntSource",.eq,.lb,.rb,.semi,.word "for",
    .lp,.word "const",.word "s",.word "of",.word "source",.rp,.lc,
    .word "bigIntSource",.dot,.word "push",.lp,.word "BigInt",.lp,.word "s",
    .rp,.rp,.semi,.rc,.word "source",.eq,.word "bigIntSource",.semi,.rc] t
  let t ← take [.word "if",.lp,.word "offset",.word "==",.word "undefined",.rp,.lc,
    .word "return",.word "target",.dot,.word "set",.lp,.word "source",.rp,.semi,.rc] t
  take [.word "return",.word "target",.dot,.word "set",.lp,.word "source",.comma,
    .word "offset",.rp,.semi,.rc] t

def setup : Reader Setup := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "targetIsResizable",.word "of",.lb,
    .word "false",.comma,.word "true",.rb,.rp,.lc] t
  source (← take pair t)

def target (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "targetAb",.eq,.word "targetIsResizable",.word "?",
    .word "new",.word "ArrayBuffer",.lp,.decimal 6,.word "*",.word "targetCtor",
    .dot,.word "BYTES_PER_ELEMENT",.rp,.colon] t
  let t ← take [.word "new",.word "ArrayBuffer",.lp,.decimal 6,.word "*",.word "targetCtor",
    .dot,.word "BYTES_PER_ELEMENT",.comma,.lc,.word "maxByteLength",.colon,
    .decimal 8,.word "*",.word "targetCtor",.dot,.word "BYTES_PER_ELEMENT",.rc,.rp,.semi] t
  let t ← take [.word "const",.word "target",.eq,.word "new",.word "targetCtor",.lp,
    .word "targetAb",.rp,.semi] t
  take [.word "if",.lp,.word "IsBigIntTypedArray",.lp,.word "target",.rp,.word "!=",
    .word "IsBigIntTypedArray",.lp,.word "taFull",.rp,.rp,.lc,.word "continue",.semi,.rc] t

end Read
end JsProof.Test262.TypedRABSetSource
