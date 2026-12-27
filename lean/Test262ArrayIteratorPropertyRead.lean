import Test262ArrayIteratorTagRead
import Test262SymbolDescriptorRead

/-! The direct SameValue observation precedes a second use of the
same prototype variable. The helper then exercises ordinary reads,
write refusal, enumerability and configurable deletion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArrayIteratorProperty
open Objects
open StringScripts (getter)
open ArrayIteratorTag (c heap owner value)
open Values (Text Datum)
open TypedArrayBrands (Tokens)
open JsProof.Test262.Properties (Probed)
abbrev lexAll := StringRegExpScan.lexAll

structure Program where
  observed : Text
  expected : Option Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def trial := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))

def check (p : Program) :=
  ArrayIteratorTag.check (.tag p.observed) &&
    decide ((p.expected = none ∨ p.expected = some (.text ArrayIterator.tag)) ∧
      p.writable = false ∧ p.enumerable = false ∧ p.configurable = true)

def Verified (p : Program) :=
  ArrayIteratorTag.Verified (.tag p.observed) ∧
    (∀ d, p.expected = some d → Objects.Value.primitive d = value) ∧
    p.writable = false ∧ p.enumerable = false ∧ p.configurable = true ∧
    ∃ t, Probed getter heap owner Tagging.tagKey value trial false t

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨first,shape,a,b,d⟩ := ok
  refine ⟨ArrayIteratorTag.verified first,?_,a,b,d,?_⟩
  · intro y eq
    rcases shape with no | yes
    · cases no.symm.trans eq
    · cases yes.symm.trans eq;rfl
  · exact JsProof.Test262.Properties.probed getter (ArrayIterator.created c).holder rfl (by decide)

def read (ts : Tokens) : Option Program := do
  let (name,seen,.word "verifyProperty" :: .lp :: .word n :: .comma ::
    .word "Symbol" :: .dot :: .word "toStringTag" :: .comma :: .lc :: xs) ←
      ArrayIteratorTag.Parser.tag ts | none
  guard (name = n)
  let f ← SymbolDescriptor.Parser.readFields 4 {} xs
  return ⟨seen,f.value,← f.writable,← f.enumerable,← f.configurable⟩

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.ArrayIteratorProperty
