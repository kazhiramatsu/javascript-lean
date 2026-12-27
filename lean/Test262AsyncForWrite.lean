import Test262AsyncForWriteCorrect

/-! Bind the complete effective Script to the FIFO execution and its
    retained state. The helper switch is fixed by the trusted harness. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite

open Destructuring.Write (Modes)

theorem all_iff {p : Program} {modes helpers} : p.all modes helpers = true ↔
    ∀ strict, modes.includes strict = true → p.check strict helpers = true := by
  cases modes with
  | both =>
    rw [Program.all, Bool.and_eq_true]
    constructor
    · intro h b _
      cases b
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h false rfl,h true rfl⟩
  | strict =>
    constructor
    · intro h b hb
      cases b
      · cases hb
      · exact h
    · exact fun h => h true rfl
  | sloppy =>
    constructor
    · intro h b hb
      cases b
      · exact h
      · cases hb
    · exact fun h => h false rfl

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes strict helpers

theorem pass {helpers : Bool} {src header body : String} {ts : Tokens} {p : Program}
    {modes : Modes} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : p.all modes helpers = true) (strict : Bool) (req : modes.includes strict = true) :
    Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,parsed,Program.checked (all_iff.mp checked strict req)⟩

theorem Pass.effects {helpers strict : Bool} {source : String}
    (ok : Pass helpers strict source) :
    ∃ ts p first history last r d final,
      LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p strict helpers first history last r d final := by
  obtain ⟨ts,p,lex,read,checked⟩ := ok
  obtain ⟨first,history,last,r,d,final,effects⟩ := Program.postcondition checked
  exact ⟨ts,p,first,history,last,r,d,final,lex,read,effects⟩

end JsProof.Test262.AsyncForWrite
