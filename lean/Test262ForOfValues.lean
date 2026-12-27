import Test262ForOfValuesRead
import NumberPrecision

/-!
Source certification connects the final assertion counts to the
actual completion step, including a terminal increment that is not
observed by the for-of body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
def Verified : Program → Prop
  | .flat (.generate xs) want n =>
    xs = want ∧ xs.length = n ∧
      Execution (generator (observe id incremented)) [] (n+1) .undef ⟨ready false xs,{}⟩
        (finish id incremented {} .undef xs)
  | .flat (.custom delta limit) want n =>
    want.length = n ∧ limit = (n+1)*delta ∧
      ∃ out, Execution (custom delta limit) [] (n+1) .undef {} out ∧
        out.state.cursor = limit ∧ out.state.observed = want
  | .flat (.string s) want n =>
    tokens s = want ∧ want.length = n ∧ Segments s (pieces s) ∧
      (pieces s).flatten = s ∧
      Execution (generator (observe id (fun i => .num (i+1)))) []
        ((pieces s).length+1) .undef ⟨ready false (tokens s),{}⟩
        (finish id (fun i => .num (i+1)) {} .undef (tokens s))
  | .nested xs outer inner =>
    ∃ rs, Nested xs xs rs (1 + xs.length * ((xs.length+1)+1)) ∧
      outer.accept (rs.map Row.outer) = true ∧
      ∀ r ∈ rs, ∃ ys, r.inner = some ys ∧ inner.accept ys = true

theorem verified {p : Program} (ok : profile.check p = true) : Verified p := by
  have actual : ∃ r, evaluate p = some r ∧ accept p r = true := verdict.mp ok
  cases p with
  | flat producer want count =>
    obtain ⟨got,n⟩ := flat_iff.mp actual
    cases producer with
    | generate xs =>
      rw [Producer.values,ordinary_exact] at got
      cases got
      subst count
      exact ⟨rfl,rfl,visits ..⟩
    | string s =>
      rw [text_values] at got
      exact ⟨Option.some.inj got,n,segmentation s,text_complete s⟩
    | custom => exact ⟨n,generic_count got n⟩
  | nested xs outer inner =>
    obtain ⟨r,got,valid⟩ := actual
    rw [evaluate,rows] at got
    cases got
    exact ⟨_,nested_exact xs xs,marked valid⟩

theorem prefix_exact {delta limit n want} (ok : profile.check (.flat (.custom delta limit) want n) = true)
    (small : limit ≤ 2^53) (k : Nat) (visited : k ≤ n+1) :
    (Values.Number.ofNat (k*delta)).finiteUnits = some (false,(k*delta)*2^1074) := by
  obtain ⟨_,same,_⟩ := verified ok
  exact Values.Number.natural_exact (Nat.le_trans (Nat.mul_le_mul_right delta visited)
    (same ▸ small))

def ExactNumbers : Program → Prop
  | .flat (.custom delta _) _ n => ∀ k, k ≤ n+1 →
      (Values.Number.ofNat (k*delta)).finiteUnits = some (false,(k*delta)*2^1074)
  | _ => True

theorem arithmetic {ts p} (parsed : read ts = some p) (ok : profile.check p = true) :
    ExactNumbers p := by
  cases p with
  | nested => exact True.intro
  | flat producer want n =>
    cases producer with
    | generate | string => exact True.intro
    | custom => exact prefix_exact ok (of_decide_eq_true (read_bounded parsed))

theorem source_verified {strict raw} (ok : Pass profile strict raw) :
    ∃ ts p, LexedWith lexAll strict raw ts ∧ read ts = some p ∧ Verified p ∧ ExactNumbers p := by
  obtain ⟨ts,p,r,lexed,parsed,got,valid⟩ := ok
  have pass : profile.check p = true := verdict.mpr ⟨r,got,valid⟩
  exact ⟨ts,p,lexed,parsed,verified pass,arithmetic parsed pass⟩

end JsProof.Test262.ForOf.Sequence
