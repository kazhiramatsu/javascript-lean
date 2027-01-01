import JSourceNamedTests
import JSourceAccessUse

/-! Discharge the projectors using the execution calculus. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key


theorem Named.script_alias {program : StringExotic.Program} {tokens : Lex.Tokens}
    {helpers : Bool} {localName field : String} {n : Nat}
    (prior : StringAccess.Compared cfg cx mode helpers program)
    (parse : StringExotic.parse tokens = some program)
    (shape : tokens.map Lex.Token.kind =
      Named.pattern localName field program.setup.text n (Named.message tokens))
    (construct : program.setup.construct = true)
    (same : Named.Same program (Assignments.ascii field) (.number (Number.ofNat n)))
    (valid : Text.Representable (Assignments.ascii localName))
    (allowed : Property.admits (Assignments.ascii localName) = true)
    (other : Assignments.ascii field ≠ Restore.decimalUnits) :
    Named.Linked cfg mode tokens program localName field n :=
  Named.link (Window.execution_projects cfg) prior parse shape construct same valid allowed other

theorem Named.exact (valid : Text.Representable name) (allowed : Property.admits name = true)
    (missing : p.job.current = none) :
    Named.Trace p valid cfg mode c ↔ p.job.word ≠ Restore.decimalUnits :=
  Named.trace_iff (Window.execution_projects cfg) valid allowed missing
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.script_alias
#print axioms JsProof.JSCert.Source.Named.exact
