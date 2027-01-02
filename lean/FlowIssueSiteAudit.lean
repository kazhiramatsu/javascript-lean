import FlowIssueSite

#print axioms JsProof.Flow.IssueSite.single
#print axioms JsProof.Flow.IssueSite.graph
#print axioms JsProof.Flow.IssueSite.render
#print axioms JsProof.Flow.IssueSite.single_entry
#print axioms JsProof.Flow.IssueSite.graph_entry

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 450000
namespace JsProof.Flow.IssueSite.Audit

private def declarations :=
  "/*魚*/ function hidden(){return \"}\";} export function sum(x){return /*å*/ (x + 0x2) /*尾*/;}"

/-- Slot two follows a private declaration. The quoted brace is part of
its string literal. The highlighted bytes exclude surrounding comments. -/
theorem utf8_span :
    single declarations 2 .postcondition = some ⟨0,"sum",46,55,some (76,85)⟩ := by rfl

theorem graph_second_file :
    graph [⟨"first.mjs","export function f(){return 1;}"⟩,
      ⟨"main.mjs","import {f} from \"./first.mjs\";\nexport function again(){return f() // hi\n}"⟩]
      2 .postcondition = some ⟨1,"again",38,47,some (62,65)⟩ := by rfl

theorem return_line_break :
    single "export function b(){return /*\n*/ \"尾\"}" 1 .postcondition =
      some ⟨0,"b",7,16,none⟩ := by rfl

theorem supplementary_literal :
    single "export function c(){return \"𠮷\" /*尾*/;}" 1 .postcondition =
      some ⟨0,"c",7,16,some (27,33)⟩ := by rfl

theorem numeric_spelling :
    single "export function n(){return 0x2a /*尾*/;}" 1 .postcondition =
      some ⟨0,"n",7,16,some (27,31)⟩ := by rfl

theorem private_rejected : single declarations 1 .precondition = none := by rfl

theorem invalid_slot :
    single declarations 0 .postcondition = none ∧ single declarations 3 .postcondition = none :=
  ⟨rfl,rfl⟩

theorem non_postcondition :
    single declarations 2 .precondition = some ⟨0,"sum",46,55,none⟩ ∧
    single declarations 2 .divergence = some ⟨0,"sum",46,55,none⟩ :=
  ⟨rfl,rfl⟩

theorem alternative_returns :
    single "export function f(x){if (x) return x; return 0;}" 1 .postcondition =
      some ⟨0,"f",7,16,none⟩ := by rfl

end JsProof.Flow.IssueSite.Audit

#print axioms JsProof.Flow.IssueSite.Audit.utf8_span
#print axioms JsProof.Flow.IssueSite.Audit.graph_second_file
#print axioms JsProof.Flow.IssueSite.Audit.return_line_break
#print axioms JsProof.Flow.IssueSite.Audit.supplementary_literal
#print axioms JsProof.Flow.IssueSite.Audit.numeric_spelling
#print axioms JsProof.Flow.IssueSite.Audit.private_rejected
#print axioms JsProof.Flow.IssueSite.Audit.invalid_slot
#print axioms JsProof.Flow.IssueSite.Audit.non_postcondition
#print axioms JsProof.Flow.IssueSite.Audit.alternative_returns
