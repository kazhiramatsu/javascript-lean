import Test262TemporalDurationTablesAssemble

/-!
A source theorem covers the entire pair of loops. The checker
establishes all rows for any suitable initial heap, with a separate
witness that the installation requirements can be realized.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

structure Certificate (helper : Bool) (body : String) where
  tree : IteratorFragments.Chunk read true body
  program : Program
  parsed : assemble tree.items = some program
  accepted : check helper program = true

def Origin (strict : Bool) (effective : String) (p : Program) :=
  ∃ header body items, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some p

def Pass (strict : Bool) (effective : String) :=
  ∃ p, Origin strict effective p ∧ Verified strict p ∧
    ∃ r fn, ∃ w t : World Unit, Initial r fn p w ∧ Executed strict r fn p w t

theorem pass {src header body : String} {helper} (cert : Certificate helper body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) := by
  have ok := verified cert.accepted strict
  exact ⟨_,⟨header,body,_,congrArg (script strict) bind,comment,cert.tree.source,
    cert.parsed⟩,ok,realized ok⟩

end JsProof.Test262.TemporalDurationTables
