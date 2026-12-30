import Test262TemporalMonthReferenceRun

/-!
Certify the entire source, including comments between the period
rows. Both strictness modes yield an inhabited family of executions
with checked ISO references and preserved object identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

def Bound (strict : Bool) (effective : String) (p : Program) :=
  ∃ header body items, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some p

theorem bound {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Bound strict (script strict src) snap.program :=
  ⟨header,body,_,congrArg (script strict) bind,comment,snap.tree.source,snap.parse⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ p, Bound strict effective p ∧ Verified strict p ∧
    ∃ r, ∃ w t : World Unit, Live r site w ∧ Executed strict r p w t

theorem prove {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (ok : check snap.program = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨snap.program,bound snap bind comment strict,valid,realized valid⟩

end JsProof.Test262.TemporalMonthReference
