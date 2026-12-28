import Test262DescriptorCallbacksRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) (p : List Statement) :=
  (!helper && p.any installation && p.any observation) && (run (initial p) p).isSome

def Verified (helper : Bool) (p : List Statement) :=
  (!helper && p.any installation && p.any observation) = true ∧ ∃ h, Steps (initial p) p h

theorem check_iff {m : Modes} {helper : Bool} {p : List Statement} :
    check m helper p = true ↔ Verified helper p := by
  unfold check Verified
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  constructor
  · intro ok
    cases result : run (initial p) p with
    | none => rw [result] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp result⟩
  · rintro ⟨t,done⟩
    rw [run_iff.mpr done]
    rfl

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p ∧ Verified helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Statement}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,(parsed syntaxOk).1,(parsed syntaxOk).2,
    check_iff.mp evaluated⟩

end JsProof.Test262.DescriptorCallbacks
