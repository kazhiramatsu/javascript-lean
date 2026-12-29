import Test262DescriptorSnapshotRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSnapshot
open DescriptorRecovery (Block)
open DescriptorScripts (Modes)

def check (m : Modes) (helper : Bool) (p : List Block) :=
  DescriptorRecovery.obligation p &&
    (!m.includes false || DescriptorRecovery.accepts false helper p) &&
    (!m.includes true || DescriptorRecovery.accepts true helper p)

def Completes (strict helper : Bool) (p : List Block) :=
  DescriptorRecovery.obligation p = true ∧
    ∃ t, DescriptorRecovery.Sequence strict helper (DescriptorRecovery.initial p) p t

theorem completes {m : Modes} {helper strict : Bool} {p : List Block}
    (ok : check m helper p = true) (required : m.includes strict = true) :
    Completes strict helper p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨observed,sloppy⟩,strictOk⟩ := ok
  refine ⟨observed,DescriptorRecovery.accepts_iff.mp ?_⟩
  cases strict
  · rw [required] at sloppy;exact sloppy
  · rw [required] at strictOk;exact strictOk

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    parse ts = some p ∧ fragment p = true ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Block}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,syntaxOk,
    (parsed syntaxOk).2.1,completes evaluated required⟩

end JsProof.Test262.DescriptorSnapshot
