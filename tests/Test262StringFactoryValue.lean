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

theorem value_bare : checked r#"function Field(){};Field.prototype.charAt=String.prototype.charAt;var box=new Field;if(box.charAt(1)!=='o'){throw new Test262Error('wrong '+box.charAt(1));}"# = some true := by kernel_rfl

theorem value_nan : checked r#"function Cell(){};Cell.prototype.charCodeAt=String.prototype.charCodeAt;var a=new Cell();assert.sameValue(a.charCodeAt(24),NaN);"# = some true := by kernel_rfl

theorem value_parent : checked r#"Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}
function Field(data){this.value=data,this.slice=String.prototype.slice;}"# = some true := by kernel_rfl

theorem value_null : checked r#"Sample.prototype.substring=String.prototype.substring;var it=new Sample(null);if(it.substring(0,2)!=='nu'){throw new Test262Error('wrong');}
function Sample(x){this.value=x;this.toString=function(){return this.value+'';};}"# = some true := by kernel_rfl

theorem value_void : checked r#"Sample.prototype.substring=String.prototype.substring;var it=new Sample(void 0);if(it.substring(0,2)!=='un'){throw new Test262Error('wrong');}
function Sample(x){this.value=x;this.toString=function(){return this.value+'';};}"# = some true := by kernel_rfl

theorem value_update : checked r#"function Change(x){this.value=x;this.toString=function(){return 'other';};this.toString=function(){return this.value+'';};}Change.prototype.charAt=String.prototype.charAt;var cell=new Change('east');assert.sameValue(cell.charAt(2),'s');"# = some true := by kernel_rfl

theorem value_forward : checked r#"Read.prototype.lastIndexOf=String.prototype.lastIndexOf;var sample=new Read('knot');if(sample.lastIndexOf('n')!==1){throw new Test262Error('position');}
function Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}"# = some true := by kernel_rfl

theorem value_prior : checked r#"var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}
function Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}"# = some true := by kernel_rfl

theorem value_query : checked r#"var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.lastIndexOf=String.prototype.lastIndexOf;var sample=new Read(7);try{var r=sample.lastIndexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}
function Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}"# = some true := by kernel_rfl

end JsProof.Test262.StringFactory.Controls

#print axioms JsProof.Test262.StringFactory.Controls.value_bare
#print axioms JsProof.Test262.StringFactory.Controls.value_nan
#print axioms JsProof.Test262.StringFactory.Controls.value_parent
#print axioms JsProof.Test262.StringFactory.Controls.value_null
#print axioms JsProof.Test262.StringFactory.Controls.value_void
#print axioms JsProof.Test262.StringFactory.Controls.value_update
#print axioms JsProof.Test262.StringFactory.Controls.value_forward
#print axioms JsProof.Test262.StringFactory.Controls.value_prior
#print axioms JsProof.Test262.StringFactory.Controls.value_query
