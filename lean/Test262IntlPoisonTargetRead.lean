import Test262IntlPoisonTargetRun
import Test262PromiseMethodLex

/-!
Only an empty dynamic function may be constructed. Keep the poison
key as data. Guard restricted productions in both methods and arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPoisonTarget
open Values Objects


open GeneratorMeta (ascii)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Program where
  kind : Kind
  lexical : Bool
  poison : Text
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ⟨.word decl,_⟩::ts := ts | none
  guard (decl = "var" ∨ decl = "const")
  let ⟨.str name,_⟩::t ← take [.word "custom",.eq,.word "new",.word "Proxy",.lp,.word "new",
    .word "Function",.lp,.rp,.comma,.lc,.word "get",.lp,.word "target",.comma,.word "key",
    .rp,.lc,.word "if",.lp,.word "key",.same] ts | none
  let t ← take [.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.word "return"] t
  guard (sameLine t)
  let ⟨.arrow,false⟩::t ← take [.word "target",.lb,.word "key",.rb,.semi,.rc,.rc,.rp,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,.lp,.rp] t | none
  let ⟨.word owner,_⟩::t ← take [.lc,.word "Reflect",.dot,.word "construct",.lp,.word "Intl",.dot] t
    | none
  let kind ← if owner = "DisplayNames" then some Kind.display else
    if owner = "Segmenter" then some Kind.segmenter else none
  let [] ← take [.comma,.lb,.rb,.comma,.word "custom",.rp,.semi,.rc,.rp,.semi] t | none
  return ⟨kind,decide (decl = "const"),name⟩

def verify (p : Program) := decide (Key.string p.poison = ConstructorRealm.protoKey)

structure Passed (p : Program) : Prop where
  keyMatched : Key.string p.poison = ConstructorRealm.protoKey
  effect : Raised p.kind
  trap : lookup (initial p.kind) proxy (Key.string p.poison) (.object proxy) =
    some (.throwValue exception,final p.kind)

theorem verified {p} (ok : verify p = true) : Passed p := by
  have matchKey : Key.string p.poison = ConstructorRealm.protoKey := of_decide_eq_true ok
  have reached := raisedHere p.kind
  refine ⟨matchKey,reached,?_⟩
  rw [matchKey]; exact reached.interrupted

end JsProof.Test262.IntlPoisonTarget
