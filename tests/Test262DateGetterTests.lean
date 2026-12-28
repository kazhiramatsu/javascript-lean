import Test262DateGetter
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateGetter.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem rollover : checked r#"var before=2678400000;var tick=2*3*500;assert.sameValue(new Date(before-1).getUTCMonth(),0);assert.sameValue(new Date(before + tick - 1).getUTCMonth(),1);assert.sameValue(new Date(87, -1, 0).getUTCMonth(),10);"# = some true := by kernel_rfl

theorem monthMismatch : checked r#"var before=2678400000;var tick=2*3*500;assert.sameValue(new Date(before-1).getUTCMonth(),0);assert.sameValue(new Date(before + tick - 1).getUTCMonth(),1);assert.sameValue(new Date(87, -1, 0).getUTCMonth(),11);"# = some false := by kernel_rfl

theorem clipZero : checked r#"assert.sameValue(new Date(-0).getTime(),0);"# = some true := by kernel_rfl

theorem signedZero : checked r#"assert.sameValue(new Date(-0).getTime(),-0);"# = some false := by kernel_rfl

theorem invalidDay : checked r#"assert.sameValue(new Date(NaN).getUTCDate(),NaN);"# = some true := by kernel_rfl

theorem wrongInvalidDay : checked r#"assert.sameValue(new Date(NaN).getUTCDate(),0);"# = some false := by kernel_rfl

theorem nowType : checked r#"assert.sameValue(typeof new Date().getTimezoneOffset(),"number");"# = some true := by kernel_rfl

theorem anyClock : checked r#"assert.sameValue(typeof new Date().getTimezoneOffset(),"object");"# = some false := by kernel_rfl

theorem overflowMonth : checked r#"assert.sameValue(new Date(2000,-1,0).getUTCFullYear(),1999);"# = some true := by kernel_rfl

theorem utcYear : checked r#"assert.sameValue(new Date(1968,0,1,0,0,0,-1).getFullYear(),1967);"# = some true := by kernel_rfl

theorem extraStatement : checked r#"assert.sameValue(new Date(-0).getTime(),0);throw 0;"# = none := by kernel_rfl

end JsProof.Test262.DateGetter.Controls

#print axioms JsProof.Test262.DateGetter.verified
#print axioms JsProof.Test262.DateGetter.realized
#print axioms JsProof.Test262.DateGetter.pass
#print axioms JsProof.Test262.DateGetter.current
#print axioms JsProof.Test262.DateGetter.tested
#print axioms JsProof.Test262.DateGetter.Controls.rollover
#print axioms JsProof.Test262.DateGetter.Controls.monthMismatch
#print axioms JsProof.Test262.DateGetter.Controls.clipZero
#print axioms JsProof.Test262.DateGetter.Controls.signedZero
#print axioms JsProof.Test262.DateGetter.Controls.invalidDay
#print axioms JsProof.Test262.DateGetter.Controls.wrongInvalidDay
#print axioms JsProof.Test262.DateGetter.Controls.nowType
#print axioms JsProof.Test262.DateGetter.Controls.anyClock
#print axioms JsProof.Test262.DateGetter.Controls.overflowMonth
#print axioms JsProof.Test262.DateGetter.Controls.utcYear
#print axioms JsProof.Test262.DateGetter.Controls.extraStatement
