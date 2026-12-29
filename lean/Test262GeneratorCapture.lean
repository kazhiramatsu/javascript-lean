import Test262GeneratorCaptureRead

/-!
Keep strict, non-strict and dual-mode checks distinct. Replaying the
wrong Script mode cannot certify a setter expectation that throws
only under strict references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def verify (group : Group) (strict : Bool) (p : Program) :=
  decide (p.group = group) && valid strict p

def both (p : Program) := verify .closed false p && verify .closed true p

def Pass (group : Group) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.group = group ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {group : Group} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify group strict p = true) : Pass group strict (script strict src) := by
  obtain ⟨g,ok⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨_,_,lexedWith lexAll bind comment lex strict,read,of_decide_eq_true g,verified ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : both p = true) (mode : Bool) : Pass .closed mode (script mode src) := by
  obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp yes
  cases mode
  · exact pass bind comment lex read sloppy
  · exact pass bind comment lex read strict
end JsProof.Test262.GeneratorCapture
