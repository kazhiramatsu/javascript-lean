import Test262StringFactory
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFactory.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem not_transfer : accepted "function Field(){};Field.prototype.charAt=String.prototype.codePointAt;var box=new Field;if(box.charAt(1)!=='o'){throw new Test262Error('wrong '+box.charAt(1));}" = false := by kernel_rfl

theorem wrong_name : accepted "function Field(){};Field.prototype.charAt=String.prototype.charAt;var box=new Other;if(box.charAt(1)!=='o'){throw new Test262Error('wrong '+box.charAt(1));}" = false := by kernel_rfl

theorem unknown : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(cell.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem shadow : accepted "String.prototype.toString=function(){return this.value+'';};var item=new String('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction String(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem param_shadow : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(String){this.value=String,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem param_missing : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=missing,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem outside : accepted "Field.prototype.toString=function(){return item.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem bad_key : accepted "Field.prototype.toString=function(){return this.valueOf+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem mutate : accepted "Field.prototype.toString=function(){this.value='bad';return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem alias : accepted "Field.prototype.toString=function(){return this.value+'';};var Field=new Field('world');if(Field.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem extra : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice;}throw new Error();" = false := by kernel_rfl

theorem replace : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){return {},this.slice=String.prototype.slice;}" = false := by kernel_rfl

theorem brace : accepted "Field.prototype.toString=function(){return this.value+'';};var item=new Field('world');if(item.slice(1,4)!=='orl'){throw new Test262Error('range');}\nfunction Field(data){this.value=data,this.slice=String.prototype.slice,}" = false := by kernel_rfl

theorem unknown_var : accepted "var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,c);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}\nfunction Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}" = false := by kernel_rfl

theorem hoist : accepted "var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var Read=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}\nfunction Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}" = false := by kernel_rfl

theorem arrow_method : accepted "var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}\nfunction Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=()=>function(){return this.value+''};}" = false := by kernel_rfl

theorem different_base : accepted "var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Other.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}\nfunction Read(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}" = false := by kernel_rfl

theorem free_late : accepted "var a={toString(){return {};},valueOf(){throw 'left';}};var b={valueOf(){throw 'right';}};Read.prototype.indexOf=String.prototype.indexOf;var sample=new Read(7);try{var r=sample.indexOf(a,b);throw new Test262Error('normal');}catch(t){if(t!=='left'){throw new Test262Error('throw '+t);}}\nfunction Another(x){this.value=x;this.toString=function(){return new Number;};this.valueOf=function(){return this.value+''};}" = false := by kernel_rfl

theorem same_source : accepted "function Cell(){};Cell.prototype.charCodeAt=String.prototype.charCodeAt;var a=new Cell();assert.sameValue(a.charCodeAt(24),a);" = false := by kernel_rfl

end JsProof.Test262.StringFactory.Boundary

#print axioms JsProof.Test262.StringFactory.Boundary.not_transfer
#print axioms JsProof.Test262.StringFactory.Boundary.wrong_name
#print axioms JsProof.Test262.StringFactory.Boundary.unknown
#print axioms JsProof.Test262.StringFactory.Boundary.shadow
#print axioms JsProof.Test262.StringFactory.Boundary.param_shadow
#print axioms JsProof.Test262.StringFactory.Boundary.param_missing
#print axioms JsProof.Test262.StringFactory.Boundary.outside
#print axioms JsProof.Test262.StringFactory.Boundary.bad_key
#print axioms JsProof.Test262.StringFactory.Boundary.mutate
#print axioms JsProof.Test262.StringFactory.Boundary.alias
#print axioms JsProof.Test262.StringFactory.Boundary.extra
#print axioms JsProof.Test262.StringFactory.Boundary.replace
#print axioms JsProof.Test262.StringFactory.Boundary.brace
#print axioms JsProof.Test262.StringFactory.Boundary.unknown_var
#print axioms JsProof.Test262.StringFactory.Boundary.hoist
#print axioms JsProof.Test262.StringFactory.Boundary.arrow_method
#print axioms JsProof.Test262.StringFactory.Boundary.different_base
#print axioms JsProof.Test262.StringFactory.Boundary.free_late
#print axioms JsProof.Test262.StringFactory.Boundary.same_source
