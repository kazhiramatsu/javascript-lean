import Test262TemporalEra
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace JsProof.Test262.TemporalEra.Controls

private def checked (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

private def scriptWith (tag value first : String) :=
  "const instance = new Temporal.PlainDate(1983,11,1,'" ++ tag ++ "');" ++
  "const base = { calendar:'gregory', day:" ++ value ++ ", era:'ad', month:11 };" ++
  r#"[Infinity,-Infinity].forEach((inf)=>{
    assert.throws(RangeError,()=>instance.equals({...base,eraYear:inf}),`eraYear property cannot be ${inf}`);
    const calls=[];
    const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,'eraYear');
    assert.throws(RangeError,()=>instance.equals({...base,eraYear:obj}));
    assert.compareArray(calls,['"# ++ first ++
  r#" eraYear.valueOf','call eraYear.valueOf'],'it fails after fetching the primitive value');
  });"#

theorem gregorian : checked (scriptWith "gregory" "7" "get") = true := by kernel_rfl
theorem wrongTag : checked (scriptWith "iso8601" "7" "get") = false := by kernel_rfl
theorem priorAbrupt : checked (scriptWith "gregory" "0" "get") = false := by kernel_rfl
theorem wrongObservation : checked (scriptWith "gregory" "7" "call") = false := by kernel_rfl
theorem trailing : checked (scriptWith "gregory" "7" "get" ++ "instance;") = false := by kernel_rfl

theorem direct : checked r#"const instance = new Temporal.PlainMonthDay(12,25,'gregory');
[Infinity,-Infinity].forEach((inf)=>{
  assert.throws(RangeError,()=>instance.toPlainDate({era:'ad',eraYear:inf}),`eraYear property cannot be ${inf}`);
  const calls=[];
  const obj=TemporalHelpers.toPrimitiveObserver(calls,inf,'eraYear');
  assert.throws(RangeError,()=>instance.toPlainDate({era:'ad',eraYear:obj}));
  assert.compareArray(calls,['get eraYear.valueOf','call eraYear.valueOf'],'it fails after fetching the primitive value');
});"# = true := by kernel_rfl

end JsProof.Test262.TemporalEra.Controls

#print axioms JsProof.Test262.TemporalEra.original
#print axioms JsProof.Test262.TemporalEra.constructorOK
#print axioms JsProof.Test262.TemporalEra.ordered
#print axioms JsProof.Test262.TemporalEra.reads
#print axioms JsProof.Test262.TemporalEra.fields
#print axioms JsProof.Test262.TemporalEra.namedValue
#print axioms JsProof.Test262.TemporalEra.verified
#print axioms JsProof.Test262.TemporalEra.pass
#print axioms JsProof.Test262.TemporalEra.Controls.gregorian
#print axioms JsProof.Test262.TemporalEra.Controls.wrongTag
#print axioms JsProof.Test262.TemporalEra.Controls.priorAbrupt
#print axioms JsProof.Test262.TemporalEra.Controls.wrongObservation
#print axioms JsProof.Test262.TemporalEra.Controls.trailing
#print axioms JsProof.Test262.TemporalEra.Controls.direct
