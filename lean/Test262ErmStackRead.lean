import Test262ResourceSyntax

/-!
Restricted complete Scripts using the constructor name selected by the source in all three positions. Reuse the stack tokenization and the existing intrinsic property vocabulary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmStack
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (key ascii str)

abbrev lex := ResourceStack.lexAll

namespace Decode
abbrev Input (A : Type) := Tokens → Option (A × Tokens)
abbrev take := ProtoRealm.Read.take
abbrev word := ProtoRealm.Read.word

def family (s : String) : Option Family :=
  if s = Resources.Kind.sync.name then some .sync
  else if s = Resources.Kind.async.name then some .async
  else none

def boolean : Input Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def message : Input Text
  | ⟨.str msg,_⟩::ts => some (msg,ts)
  | _ => none

def flagField (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,rest) ← boolean (← take [.word name,.colon] ts)
  let more ← take [.comma] rest
  some (b,more)
end Decode

structure Program where
  family : Family
  typeText : Text
  message : Text
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ts ← Decode.take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] ts
  let (name,t) ← Decode.word ts
  let f ← Decode.family name
  let (ty,t) ← Decode.message (← Decode.take [.comma] t)
  let (msg,t) ← Decode.message (← Decode.take [.comma] t)
  let t ← Decode.take [.rp,.semi,.word "verifyProperty",.lp,.word name,.comma,
    .str (ascii "prototype"),.comma,.lc,.word "value",.colon,.word name,.dot,
    .word "prototype",.comma] t
  let (w,t) ← Decode.flagField "writable" t
  let (e,t) ← Decode.flagField "enumerable" t
  let (c,t) ← Decode.flagField "configurable" t
  let [] ← Decode.take [.rc,.rp,.semi] t | none
  some ⟨f,ty,msg,w,e,c⟩

end JsProof.Test262.ErmStack
