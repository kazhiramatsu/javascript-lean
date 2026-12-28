import Test262BoundMetadataRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) (p : List Command) :=
  p.any Command.observation && (run helper start p).isSome

def Verified (helper : Bool) (p : List Command) :=
  p.any Command.observation = true ∧ ∃ h, Steps helper start p h

theorem check_iff {m : Modes} {helper : Bool} {p : List Command} :
    check m helper p = true ↔ Verified helper p := by
  unfold check Verified
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  constructor
  · intro ok
    cases result : run helper start p with
    | none => rw [result] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp result⟩
  · rintro ⟨t,done⟩
    rw [run_iff.mpr done]
    rfl

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p ∧ Verified helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Command}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,(parsed syntaxOk).1,(parsed syntaxOk).2,
    check_iff.mp evaluated⟩

end JsProof.Test262.BoundMetadata
