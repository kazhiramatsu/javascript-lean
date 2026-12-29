import Test262DateRelative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateRelative.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateRelative.lexAll s | return false
  return (DateRelative.parse ts).isSome

theorem excluded_lone_argument : admitted r#"assertRelativeDateMs(new Date(60000), 60000);
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assertRelativeDateMs(new Date(1970,0,1,0,0,0,0,0), 0);
"# = false := by kernel_rfl
theorem excluded_unary_hole : admitted r#"assertRelativeDateMs(new Date(1970,,31), 0);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assertRelativeDateMs;
assertRelativeDateMs(new Date(1968,24), 0);
"# = false := by kernel_rfl
theorem excluded_helper : admitted r#"assertRelativeDateMinutes(new Date(1968,24), 0);
"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"assertRelativeDateMs(new Date(1968,24), 0);
new Date();
"# = false := by kernel_rfl
theorem excluded_signed_zero : admitted r#"assertRelativeDateMs(new Date(1970,0), -0);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateRelative.Boundary.excluded_lone_argument
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_extra
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_unary_hole
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_helper
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_outside
#print axioms JsProof.Test262.DateRelative.Boundary.excluded_signed_zero

theorem helper_scale : DateRelative.helper r#"/* Synthetic declaration for the offset calculation */
function assertRelativeDateMs(date,expectedMs){
  var actualMs=date.valueOf(); var localOffset=date.getTimezoneOffset()*60001;
  if(actualMs-localOffset!==expectedMs){throw new Test262Error('Value '+date+' expected '+expectedMs+' now');}
}
"# = false := by kernel_rfl
#print axioms JsProof.Test262.DateRelative.Boundary.helper_scale

theorem helper_wrong_receiver : DateRelative.helper r#"/* Synthetic declaration for the offset calculation */
function assertRelativeDateMs(date,expectedMs){
  var actualMs=date.valueOf(); var localOffset=other.getTimezoneOffset()*60000;
  if(actualMs-localOffset!==expectedMs){throw new Test262Error('Value '+date+' expected '+expectedMs+' now');}
}
"# = false := by kernel_rfl
#print axioms JsProof.Test262.DateRelative.Boundary.helper_wrong_receiver

theorem helper_equality : DateRelative.helper r#"/* Synthetic declaration for the offset calculation */
function assertRelativeDateMs(date,expectedMs){
  var actualMs=date.valueOf(); var localOffset=date.getTimezoneOffset()*60000;
  if(actualMs-localOffset===expectedMs){throw new Test262Error('Value '+date+' expected '+expectedMs+' now');}
}
"# = false := by kernel_rfl
#print axioms JsProof.Test262.DateRelative.Boundary.helper_equality

theorem helper_line_throw : DateRelative.helper r#"/* Synthetic declaration for the offset calculation */
function assertRelativeDateMs(date,expectedMs){
  var actualMs=date.valueOf(); var localOffset=date.getTimezoneOffset()*60000;
  if(actualMs-localOffset!==expectedMs){throw
new Test262Error('Value '+date+' expected '+expectedMs+' now');}
}
"# = false := by kernel_rfl
#print axioms JsProof.Test262.DateRelative.Boundary.helper_line_throw

end JsProof.Test262.DateRelative.Boundary
