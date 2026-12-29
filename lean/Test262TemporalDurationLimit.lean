import Test262TemporalDurationLimitRead

/-!
The proposed tree is not trusted. Every fragment must recognize its
entire spelling, the ordered pieces must assemble to a single program,
and each row must fail validation after successful conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

structure Certificate (body : String) where
  tree : IteratorFragments.Chunk read true body
  program : Program
  parsed : assemble tree.items = some program
  accepted : check program = true

def Origin (mode : Bool) (effective : String) (p : Program) :=
  ∃ header body items, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some p

def Pass (mode : Bool) (effective : String) :=
  ∃ p, Origin mode effective p ∧ Verified mode p

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨_,⟨header,body,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed⟩,
    verified cert.accepted strict⟩

theorem execution {mode effective} (h : Pass mode effective) :
    ∃ p, Origin mode effective p ∧ 0 < p.rows.length ∧
      ∃ r fn, ∃ w t : World Unit, Initial r fn p w ∧ Executed mode r fn p w t := by
  obtain ⟨p,src,run⟩ := h
  exact ⟨p,src,run.1,realized run⟩

end JsProof.Test262.TemporalDurationLimit
