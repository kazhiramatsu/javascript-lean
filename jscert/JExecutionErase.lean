import JExecutionEraseDispatch
import JExecutionEraseChain
import JErase

/-! Interface to the full generated execution and erasure tables.
The entry-point theorems below keep both parser input and every
judgment index fixed. The raw projections explicitly request local
well-formedness. This is a forward statement inside Lean. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Erasure.Repaired
open Concrete Typed Values


variable {cfg : Input} {P : Judgment → Prop} {g : Judgment}

theorem projection (cfg : Input) : Projection cfg := @projectStep cfg

/-- The unrestricted typed target is the original relation with *only*
the signed-zero cases added. The child list has its original order. -/
theorem toReference (d : Execution.Derives cfg g) : Complete cfg g :=
  Projection.forward (projection cfg) d

theorem toReferenceOpen (d : Execution.Open cfg P g) : Extended cfg P g :=
  Projection.forwardOpen (projection cfg) d

/-- In the unmodified relation one can derive the same conclusion
or find a concrete path down an execution proof to a signed-zero use. -/
theorem referenceOrZero (d : Execution.Derives cfg g) : Typed.Derives cfg g ∨ ReachesZero cfg g :=
  Projection.agreeOrWitness (projection cfg) d

theorem toTyped (d : Execution.Derives cfg g) (safe : Invariant cfg P) (entry : P g) :
    Typed.Derives cfg g :=
  (safe.withoutSignedZero d entry).reference (projection cfg)

theorem toRaw {extra signed check}
    (d : Execution.Derives cfg g) (safe : Transport (table cfg) extra signed check P) (entry : P g) :
    Projected cfg extra signed check (erase g) :=
  safe.raw (projection cfg) d entry

theorem toOriginal (d : Execution.Derives cfg g)
    (safe : Transport (table cfg) false false false P) (entry : P g) :
    JSCert.Derives (model cfg) (erase g) :=
  original.mp (toRaw d safe entry)

theorem toOriginalChecked (d : Execution.Derives cfg g)
    (safe : Transport (table cfg) false false true P) (entry : P g) :
    Concrete.Checked cfg (erase g) :=
  originalChecked.mp (toRaw d safe entry)

end JsProof.JSCert.Erasure.Repaired

#print axioms JsProof.JSCert.Erasure.Repaired.projection
#print axioms JsProof.JSCert.Erasure.Repaired.toReference
#print axioms JsProof.JSCert.Erasure.Repaired.toReferenceOpen
#print axioms JsProof.JSCert.Erasure.Repaired.referenceOrZero
#print axioms JsProof.JSCert.Erasure.Repaired.toTyped
#print axioms JsProof.JSCert.Erasure.Repaired.toRaw
#print axioms JsProof.JSCert.Erasure.Repaired.toOriginal
#print axioms JsProof.JSCert.Erasure.Repaired.toOriginalChecked
