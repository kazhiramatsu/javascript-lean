import Test262TemporalDurationStringRead

/-!
Both effective modes consume the whole source. The helper bit separates
the TemporalHelpers contract from the primitive SameValue observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

def Verified (strict helper : Bool) (p : Program) :=
  p.site.target.Listed ∧ ∀ {S} (r : Realm) (w : World S), Ambient r p.site w →
    ∃ t, Runs strict helper r p.site false [] w p.steps t ∧ w.extendsHeap t

theorem verified {helper p} (ok : check helper p = true) (strict : Bool) : Verified strict helper p := by
  rw [check,Bool.and_eq_true] at ok
  exact ⟨TemporalBuiltin.listed ok.1,fun r w ambient =>
    runs strict ambient (fun _ _ found => by cases found) ok.2⟩

def Pass (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict helper p

theorem pass {helper src header body ts p}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

theorem execution {helper strict src} (h : Pass helper strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ∃ r, ∃ w t : World Unit, Ambient r p.site w ∧ Runs strict helper r p.site false [] w p.steps t := by
  obtain ⟨ts,p,lex,syntaxOk,_,run⟩ := h
  obtain ⟨t,proof,_⟩ := run _ _ (Example.ambient p.site)
  exact ⟨_,_,lex,syntaxOk,_,_,t,Example.ambient p.site,proof⟩

end JsProof.Test262.TemporalDurationString
