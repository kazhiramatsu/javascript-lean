import Test262FunctionBodyConversionArguments

/-! CreateDynamicFunction aborts at step 9 before HostEnsureCanCompileStrings, ParseText or GetPrototypeFromConstructor. The result is independent of the host's policy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

theorem host_independent (host : Host) (t : Trace) (v : Scalar)
    (form : Form) (ps : List Text) :
    construct host t (builder form ps v) = some (.thrown v,after t v) := by
  rw [construct,converted_iff.mpr (failed t v form ps)]
  rfl

theorem no_compile (t : Trace) (v : Scalar) (form : Form) (ps : List Text)
    {parts u} (normal : Prepared argument toText t (builder form ps v).args (.ok parts,u)) :
    False := by
  have eq := Option.some.inj
    ((converted_iff.mpr normal).symm.trans (converted_iff.mpr (failed t v form ps)))
  cases eq

theorem ordered (t : Trace) (v : Scalar) (form : Form) (ps : List Text) :
    Created t (builder form ps v) (.thrown v) (after t v) :=
  .failed (failed t v form ps)

end JsProof.Test262.FunctionBodyConversion
