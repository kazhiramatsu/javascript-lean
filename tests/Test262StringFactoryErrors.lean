import Test262StringFactory
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringFactory.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_receiver : checked r#"Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='nde'){throw new Test262Error('range');}
function Field(data){this.value=data,this.slice=String.prototype.slice;}"# = some false := by kernel_rfl

theorem errors_prior : checked r#"var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='right'){throw new Test262Error('throw '+t);}}
function Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}"# = some false := by kernel_rfl

theorem errors_last : checked r#"function Change(x){this.value=x;this.toString=function(){return 'other';};this.toString=function(){return this.value+'';};}Change.prototype.charAt=String.prototype.charAt;var cell=new Change('east');assert.sameValue(cell.charAt(2),'h');"# = some false := by kernel_rfl

theorem errors_value : checked r#"Read.prototype.lastIndexOf=String.prototype.lastIndexOf;var sample=new Read('knot');if(sample.lastIndexOf('n')!==0){throw new Test262Error('position');}
function Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}"# = some false := by kernel_rfl

theorem errors_nan : checked r#"function Cell(){};Cell.prototype.charCodeAt=String.prototype.charCodeAt;var a=new Cell();assert.sameValue(a.charCodeAt(0),NaN);"# = some false := by kernel_rfl

end JsProof.Test262.StringFactory.Controls

#print axioms JsProof.Test262.StringFactory.Controls.errors_receiver
#print axioms JsProof.Test262.StringFactory.Controls.errors_prior
#print axioms JsProof.Test262.StringFactory.Controls.errors_last
#print axioms JsProof.Test262.StringFactory.Controls.errors_value
#print axioms JsProof.Test262.StringFactory.Controls.errors_nan
