import Test262TemporalLunarPairRun

/-!
Every row is read as one complete element, including the separating
comma. Neither comments nor newlines are dropped from the source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def Bound (strict : Bool) (effective : String) (p : Program) :=
  ∃ header body items, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some p

theorem bound {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Bound strict (script strict src) snap.program :=
  ⟨header,body,_,congrArg (script strict) bind,comment,snap.tree.source,snap.parse⟩

def accepts (text : String) : Bool := Id.run do
  let .ok ts := lexAll text | return false
  let some q := parse ts | return false
  return check q

end JsProof.Test262.TemporalLunarPair
