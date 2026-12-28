import Test262LexicalInitScenario

/-!
Executable checks use a fresh closed environment. The proof covers either Annex B host policy, both language modes, arbitrary captured parents and unrelated store contents. A post-initialization call is an independent postcondition rather than another source assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
/-- The successful helper call contributes a nonempty undefined completion.
The following lexical declaration supplies an empty value. IIFEs without
explicit returns likewise produce undefined. -/
def conclusion (p : Program) : Option Objects.Value :=
  let asserted := some Objects.Value.undef
  let tail : Option Objects.Value := none
  if p.captures then
    match p.whereAt with
    | .procedure => some .undef
    | _ => tail.orElse (fun _ => asserted)
  else asserted

theorem script_result (p : Program) : conclusion p = some .undef := by
  unfold conclusion
  cases p.captures <;> cases p.whereAt <;> rfl

def Scenario (p : Program) (strict annex : Bool) (i : Site) (parent : Chain) (s : Store) : Prop :=
  ∃ r, run p strict annex i parent s = some r ∧
    r = target p strict annex i s ∧
    r.error = .temporal i ∧ lookup i r.atCatch = some ⟨p.fixed,.tdz⟩ ∧
    (∀ j, i ≠ j → lookup j r.finalStore = lookup j s) ∧
    ∀ b, p.use = .closure b →
      let f : Closure := ⟨env p i parent,strict,b⟩
      f.call r.atCatch = some (.error (.temporal i),r.atCatch) ∧
      f.call r.finalStore = some (afterwards i p.fixed r.finalStore b)

theorem verified (p strict annex i parent s) : Scenario p strict annex i parent s := by
  have ran := run_exact p strict annex i parent s
  obtain ⟨err,tdz,_,unchanged⟩ := witness ran
  exact ⟨_,ran,rfl,err,tdz,unchanged,fun _ => recalled ran⟩

def Observed (p : Program) : Prop :=
  p.allowed = true ∧ conclusion p = some .undef ∧
  ∀ strict annex i parent s, Scenario p strict annex i parent s

def check (p : Program) : Bool :=
  p.allowed && (decide (run p false true 0 [] [] = some (target p false true 0 [])) &&
    decide (run p true true 0 [] [] = some (target p true true 0 [])))

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨allowed,_⟩
    exact ⟨allowed,script_result p,verified p⟩
  · intro h
    exact ⟨h.1,run_exact ..,run_exact ..⟩

end JsProof.Test262.LexicalInit
