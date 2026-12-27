import Test262DynamicUnary
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicUnary.Tests

private def decl := "const item={x:7};"
private def remove := "import(delete item.x);"
private def types := "import(void 0);import(typeof {});import(+void 0);import(-void 0);"
private def bools := "import(!void 0);import(~void 0);"
private def nested := "import(delete void typeof +-~!0);"
private def graph (s : String) : List Modules.File := [⟨"./u.js",s⟩]
private def input := decl ++ remove ++ types ++ bools ++ nested

theorem diagnostic : ∀ strict, Diagnostic .unary strict (graph input) := both (by kernel_rfl)
theorem wrong_field : check (graph (decl ++ "import(delete item.z);" ++ types ++ bools ++ nested)) =
    false := by kernel_rfl
theorem lost_request : check (graph (decl ++ remove ++ types ++ nested)) = false := by kernel_rfl
theorem scope : check (graph (decl ++ "import(delete extra.x);" ++ types ++ bools ++ nested)) =
    false := by kernel_rfl
theorem strict_early_error : check (graph (decl ++ "import(delete item);" ++ types ++ bools ++ nested)) =
    false := by kernel_rfl
theorem token : check (graph (decl ++ remove ++ types ++ "import(!void 0);import('~');" ++ nested)) =
    false := by kernel_rfl
theorem poisoned_proto : check (graph ("const item={__proto__:7};import(delete item.__proto__);"
    ++ types ++ bools ++ nested)) = false := by kernel_rfl
theorem trailing : check (graph (input ++ "void 0;")) = false := by kernel_rfl
theorem wrong_host_graph : check ((graph input) ++ [⟨"./dep.js",""⟩]) = false := by kernel_rfl

theorem swapped : ∃ t, Unhandled [1,0,2,3,4,5,6,7] t :=
  issue_order _ (List.Perm.swap 0 1 [2,3,4,5,6,7])

theorem repeated_name : path 3 = path 4 ∧ error 3 ≠ error 4 :=
  ⟨rfl,independent (by decide)⟩
theorem nested_detail : complement (.ofNat 1) = .ofInt (-2) := by kernel_rfl
theorem sign_boundary : signed32 2147483648 = -2147483648 ∧ signed32 4294967295 = -1 ∧
    signed32 4294967296 = 0 := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end JsProof.Test262.DynamicUnary.Tests

#print axioms JsProof.Test262.DynamicUnary.error
#print axioms JsProof.Test262.DynamicUnary.reply
#print axioms JsProof.Test262.DynamicUnary.ready
#print axioms JsProof.Test262.DynamicUnary.Delivered
#print axioms JsProof.Test262.DynamicUnary.unique
#print axioms JsProof.Test262.DynamicUnary.all_refused
#print axioms JsProof.Test262.DynamicUnary.any_order
#print axioms JsProof.Test262.DynamicUnary.Store
#print axioms JsProof.Test262.DynamicUnary.truncateNumber
#print axioms JsProof.Test262.DynamicUnary.signed32
#print axioms JsProof.Test262.DynamicUnary.int32
#print axioms JsProof.Test262.DynamicUnary.complement
#print axioms JsProof.Test262.DynamicUnary.nonfinite
#print axioms JsProof.Test262.DynamicUnary.signed_bounds
#print axioms JsProof.Test262.DynamicUnary.Operator
#print axioms JsProof.Test262.DynamicUnary.Term
#print axioms JsProof.Test262.DynamicUnary.Intermediate
#print axioms JsProof.Test262.DynamicUnary.scalar
#print axioms JsProof.Test262.DynamicUnary.readValue
#print axioms JsProof.Test262.DynamicUnary.remove
#print axioms JsProof.Test262.DynamicUnary.kind
#print axioms JsProof.Test262.DynamicUnary.truth
#print axioms JsProof.Test262.DynamicUnary.numeric
#print axioms JsProof.Test262.DynamicUnary.simple
#print axioms JsProof.Test262.DynamicUnary.applyOp
#print axioms JsProof.Test262.DynamicUnary.eval
#print axioms JsProof.Test262.DynamicUnary.stringify
#print axioms JsProof.Test262.DynamicUnary.delete_configurable
#print axioms JsProof.Test262.DynamicUnary.delete_value
#print axioms JsProof.Test262.DynamicUnary.piece
#print axioms JsProof.Test262.DynamicUnary.scan
#print axioms JsProof.Test262.DynamicUnary.Scanned
#print axioms JsProof.Test262.DynamicUnary.scanned
#print axioms JsProof.Test262.DynamicUnary.Binding
#print axioms JsProof.Test262.DynamicUnary.declaration
#print axioms JsProof.Test262.DynamicUnary.operator
#print axioms JsProof.Test262.DynamicUnary.term
#print axioms JsProof.Test262.DynamicUnary.statement
#print axioms JsProof.Test262.DynamicUnary.series
#print axioms JsProof.Test262.DynamicUnary.Statements
#print axioms JsProof.Test262.DynamicUnary.statements
#print axioms JsProof.Test262.DynamicUnary.nested
#print axioms JsProof.Test262.DynamicUnary.operands
#print axioms JsProof.Test262.DynamicUnary.script
#print axioms JsProof.Test262.DynamicUnary.Parsed
#print axioms JsProof.Test262.DynamicUnary.parsed
#print axioms JsProof.Test262.DynamicUnary.Request
#print axioms JsProof.Test262.DynamicUnary.State
#print axioms JsProof.Test262.DynamicUnary.holder
#print axioms JsProof.Test262.DynamicUnary.initial
#print axioms JsProof.Test262.DynamicUnary.cleared
#print axioms JsProof.Test262.DynamicUnary.post
#print axioms JsProof.Test262.DynamicUnary.step
#print axioms JsProof.Test262.DynamicUnary.execute
#print axioms JsProof.Test262.DynamicUnary.requests
#print axioms JsProof.Test262.DynamicUnary.first
#print axioms JsProof.Test262.DynamicUnary.awaiting
#print axioms JsProof.Test262.DynamicUnary.complete
#print axioms JsProof.Test262.DynamicUnary.deletion
#print axioms JsProof.Test262.DynamicUnary.started
#print axioms JsProof.Test262.DynamicUnary.numeric_cases
#print axioms JsProof.Test262.DynamicUnary.nested_value
#print axioms JsProof.Test262.DynamicUnary.executed
#print axioms JsProof.Test262.DynamicUnary.gone
#print axioms JsProof.Test262.DynamicUnary.ids
#print axioms JsProof.Test262.DynamicUnary.path
#print axioms JsProof.Test262.DynamicUnary.paths
#print axioms JsProof.Test262.DynamicUnary.eight
#print axioms JsProof.Test262.DynamicUnary.unsubscribed
#print axioms JsProof.Test262.DynamicUnary.allocated
#print axioms JsProof.Test262.DynamicUnary.independent
#print axioms JsProof.Test262.DynamicUnary.Unhandled
#print axioms JsProof.Test262.DynamicUnary.issue_order
#print axioms JsProof.Test262.DynamicUnary.no_clean
#print axioms JsProof.Test262.DynamicUnary.Kind
#print axioms JsProof.Test262.DynamicUnary.check
#print axioms JsProof.Test262.DynamicUnary.Observed
#print axioms JsProof.Test262.DynamicUnary.Diagnostic
#print axioms JsProof.Test262.DynamicUnary.both
#print axioms JsProof.Test262.DynamicUnary.Tests.diagnostic
#print axioms JsProof.Test262.DynamicUnary.Tests.wrong_field
#print axioms JsProof.Test262.DynamicUnary.Tests.lost_request
#print axioms JsProof.Test262.DynamicUnary.Tests.scope
#print axioms JsProof.Test262.DynamicUnary.Tests.strict_early_error
#print axioms JsProof.Test262.DynamicUnary.Tests.token
#print axioms JsProof.Test262.DynamicUnary.Tests.poisoned_proto
#print axioms JsProof.Test262.DynamicUnary.Tests.trailing
#print axioms JsProof.Test262.DynamicUnary.Tests.wrong_host_graph
#print axioms JsProof.Test262.DynamicUnary.Tests.swapped
#print axioms JsProof.Test262.DynamicUnary.Tests.repeated_name
#print axioms JsProof.Test262.DynamicUnary.Tests.nested_detail
#print axioms JsProof.Test262.DynamicUnary.Tests.sign_boundary
