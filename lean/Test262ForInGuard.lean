import Test262ForInGuardRead

/-!
Reconstruct the guarded check and its exact ordinary walk from
a passing source. The execution model is identical in both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

theorem own_checked {v qs wanted}
    (ok : Observed (.count v qs wanted)) :
    ∃ ks, Objects.ForIn.Walk Objects.ForIn.still (world v) (Objects.ForIn.start 0) ks (world v) ∧
      valid (observations (holder v) ks qs) wanted = true ∧
      ∀ q, count (holder v) q ks ≤ 1 ∧ (count (holder v) q ks = 1 ↔
        ∃ d, (holder v).own (.string q) = some d ∧ d.enumerable = true) := by
  cases ok with
  | count result pass =>
    obtain ⟨ks,walk,rfl,correct⟩ := summary result
    exact ⟨ks,walk,pass,correct⟩

end JsProof.Test262.ForInGuard
