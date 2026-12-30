import Test262SmYieldIdentifierRun

/-!
The only positive profile is a non-strict Script. A strict directive cannot be inserted silently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmYieldIdentifier
def Runs (p : Program) := ∃ t, Executes p t
def approved (p : Program) := (run p).isSome

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  unfold approved
  cases e : run p with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨t,h⟩; have found := run_iff.mpr h; rw [e] at found; cases found
  | some t => exact ⟨fun _ => ⟨t,run_iff.mp e⟩,fun _ => rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ read strict ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass false (script false raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem strict_impossible (s : String) : ¬ Pass true s := by
  rintro ⟨ts,p,_,seen,_⟩
  rw [strict_error] at seen
  cases seen

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ read strict ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,parsed,checked⟩ := ok
  exact ⟨ts,p,spelling,parsed,approved_iff.mpr checked⟩

end JsProof.Test262.SmYieldIdentifier
