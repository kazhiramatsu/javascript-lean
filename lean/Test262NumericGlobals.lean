import Test262NumericGlobalsRead

/-!
Source-to-execution bridge with all ordinary and exotic conversions, including retained effects after a throw. The first handled assertion is followed by a uniquely determined remainder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
open JsProof.Objects.Conversion (valueOfKey toStringKey)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.effects (ok : Pass strict source) :
    ∃ ts p q qs start t u, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.actions = q :: qs ∧ Observed p.kind p.start.heap q start t ∧ Steps p.kind t qs u ∧
      ∀ final, trace p.kind p.start.heap p.actions = some final ↔ final = u := by
  obtain ⟨ts,p,spelling,read,nonempty,u,steps⟩ := ok
  cases eq : p.actions with
  | nil => contradiction
  | cons q qs =>
    rw [eq] at steps
    have unique := trace_iff.mpr steps
    cases steps with
    | next each rest =>
      refine ⟨_,_,_,_,_,_,_,spelling,read,eq,each,rest,?_⟩
      intro v
      rw [eq,unique]
      exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

end JsProof.Test262.NumericGlobals
