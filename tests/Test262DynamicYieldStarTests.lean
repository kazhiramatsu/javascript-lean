import Test262DynamicYieldStar
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicYieldStar.Tests

private def header := "function *sequence() { import(yield"
private def body := " * ['x','y']); }"
private def source := header ++ body
theorem dormant : ∀ strict, Pass strict source := both (by kernel_rfl)
theorem newline : check (header ++ "/*\n*/" ++ body) = false := by kernel_rfl
theorem actually_called : check (source ++ " sequence().next();") = false := by kernel_rfl
theorem global_call : check (source ++ " import('other');") = false := by kernel_rfl
theorem hole : check (header ++ " * ['x',,'y']); }") = false := by kernel_rfl
theorem side_effect : check (header ++ " * ['x',tick()]); }") = false := by kernel_rfl
theorem unsupported_next : check (header ++ " * iterator); }") = false := by kernel_rfl
theorem not_declaration : check ("*sequence() { import(yield" ++ body) = false := by kernel_rfl
theorem early_close : check (header ++ " * ['x']; }") = false := by kernel_rfl

private def record : Host (List Values.Text) := fun x state => some (x::state)
theorem hypothetical : yields record 2 (.active true [[120],[121]]) [] =
    some ([[120],[121]],.active false [],[]) := by kernel_rfl
theorem last_pull : pull record [] (.active false []) =
    some (none,.completed,[[117,110,100,101,102,105,110,101,100]]) := by kernel_rfl
theorem no_repeat : pull record [missing] .completed =
    some (none,.completed,[missing]) := by kernel_rfl

end JsProof.Test262.DynamicYieldStar.Tests

#print axioms JsProof.Test262.DynamicYieldStar.Declaration
#print axioms JsProof.Test262.DynamicYieldStar.elements
#print axioms JsProof.Test262.DynamicYieldStar.ArrayTail
#print axioms JsProof.Test262.DynamicYieldStar.array_read
#print axioms JsProof.Test262.DynamicYieldStar.ArrayTail.reads
#print axioms JsProof.Test262.DynamicYieldStar.head
#print axioms JsProof.Test262.DynamicYieldStar.parse
#print axioms JsProof.Test262.DynamicYieldStar.read
#print axioms JsProof.Test262.DynamicYieldStar.Parsed
#print axioms JsProof.Test262.DynamicYieldStar.parsed
#print axioms JsProof.Test262.DynamicYieldStar.Cursor
#print axioms JsProof.Test262.DynamicYieldStar.Host
#print axioms JsProof.Test262.DynamicYieldStar.missing
#print axioms JsProof.Test262.DynamicYieldStar.pull
#print axioms JsProof.Test262.DynamicYieldStar.yields
#print axioms JsProof.Test262.DynamicYieldStar.through
#print axioms JsProof.Test262.DynamicYieldStar.dispatch
#print axioms JsProof.Test262.DynamicYieldStar.finished
#print axioms JsProof.Test262.DynamicYieldStar.Global
#print axioms JsProof.Test262.DynamicYieldStar.initial
#print axioms JsProof.Test262.DynamicYieldStar.ready
#print axioms JsProof.Test262.DynamicYieldStar.Instruction
#print axioms JsProof.Test262.DynamicYieldStar.step
#print axioms JsProof.Test262.DynamicYieldStar.execute
#print axioms JsProof.Test262.DynamicYieldStar.code
#print axioms JsProof.Test262.DynamicYieldStar.registered
#print axioms JsProof.Test262.DynamicYieldStar.invoked
#print axioms JsProof.Test262.DynamicYieldStar.check
#print axioms JsProof.Test262.DynamicYieldStar.continued
#print axioms JsProof.Test262.DynamicYieldStar.Normal
#print axioms JsProof.Test262.DynamicYieldStar.normal
#print axioms JsProof.Test262.DynamicYieldStar.Pass
#print axioms JsProof.Test262.DynamicYieldStar.both
#print axioms JsProof.Test262.DynamicYieldStar.pass_iff
#print axioms JsProof.Test262.DynamicYieldStar.Parsed.counterfactual
#print axioms JsProof.Test262.DynamicYieldStar.Tests.dormant
#print axioms JsProof.Test262.DynamicYieldStar.Tests.newline
#print axioms JsProof.Test262.DynamicYieldStar.Tests.actually_called
#print axioms JsProof.Test262.DynamicYieldStar.Tests.global_call
#print axioms JsProof.Test262.DynamicYieldStar.Tests.hole
#print axioms JsProof.Test262.DynamicYieldStar.Tests.side_effect
#print axioms JsProof.Test262.DynamicYieldStar.Tests.unsupported_next
#print axioms JsProof.Test262.DynamicYieldStar.Tests.not_declaration
#print axioms JsProof.Test262.DynamicYieldStar.Tests.early_close
#print axioms JsProof.Test262.DynamicYieldStar.Tests.hypothetical
#print axioms JsProof.Test262.DynamicYieldStar.Tests.last_pull
#print axioms JsProof.Test262.DynamicYieldStar.Tests.no_repeat
