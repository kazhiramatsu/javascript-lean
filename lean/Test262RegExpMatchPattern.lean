import Test262RegExpMatchScan

/-! A matched token has explicit source and optional single g or u.
There is no flag inference from the later species result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatch
open Values (Text)

structure Literal where
  pattern : Pattern
  flags : Text
  deriving Lean.ToExpr

def Literal.read (name : String) : Option Literal := do
  if let some p := Pattern.parse name then return ⟨p,[]⟩
  let suffix :: rev := (bytes name).reverse | none
  guard (suffix = 'g' ∨ suffix = 'u')
  let p ← Pattern.parse (String.ofList rev.reverse)
  return ⟨p,[suffix.toNat]⟩

def Literal.valid (x : Literal) := x.pattern.valid && supported x.pattern.source x.flags

def Literal.realm (x : Literal) := (literal x.flags).2

theorem Literal.stored (x : Literal) :
    StringFlags.original x.realm.scope literalId = some x.flags ∧
    x.realm.heap.node literalId = some StringFlags.literal :=
  ⟨(allocated x.flags).2.2.2,(allocated x.flags).2.2.1⟩

end JsProof.Test262.RegExpMatch
