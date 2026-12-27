import Test262Frame
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FrameScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem payload_bool_false : checked r#"var arr=[7].map(function(){return this.valueOf();},false);assert.sameValue(arr[0],false);"# = some true := by kernel_rfl

theorem payload_bool_false_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},false);assert.sameValue(arr[0],true);"# = some false := by kernel_rfl

theorem payload_number_zero : checked r#"var arr=[7].map(function(){return this.valueOf();},-0);assert.sameValue(arr[0],-0);"# = some true := by kernel_rfl

theorem payload_number_zero_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},-0);assert.sameValue(arr[0],0);"# = some false := by kernel_rfl

theorem payload_numeric : checked r#"var arr=[7].map(function(){return this.valueOf();},73);assert.sameValue(arr[0],73);"# = some true := by kernel_rfl

theorem payload_numeric_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},73);assert.sameValue(arr[0],-73);"# = some false := by kernel_rfl

theorem payload_nan : checked r#"var arr=[7].map(function(){return this.valueOf();},NaN);assert.sameValue(arr[0],NaN);"# = some true := by kernel_rfl

theorem payload_nan_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},NaN);assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem payload_text : checked r#"var arr=[7].map(function(){return this.valueOf();},'x');assert.sameValue(arr[0],'x');"# = some true := by kernel_rfl

theorem payload_text_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},'x');assert.sameValue(arr[0],'X');"# = some false := by kernel_rfl

theorem payload_empty : checked r#"var arr=[7].map(function(){return this.valueOf();},'');assert.sameValue(arr[0],'');"# = some true := by kernel_rfl

theorem payload_empty_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},'');assert.sameValue(arr[0],' ');"# = some false := by kernel_rfl

theorem payload_infinite : checked r#"var arr=[7].map(function(){return this.valueOf();},Infinity);assert.sameValue(arr[0],Infinity);"# = some true := by kernel_rfl

theorem payload_infinite_wrong : checked r#"var arr=[7].map(function(){return this.valueOf();},Infinity);assert.sameValue(arr[0],-Infinity);"# = some false := by kernel_rfl

theorem date : checked r#"var obj=new Date(0);var arr=[obj].map(function(v){return this===v&&this instanceof Date&&Object.prototype.toString.call(this)==='[object Date]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem date_wrong : checked r#"var obj=new Date(0);var arr=[obj].map(function(v){return this===v&&this instanceof Date&&Object.prototype.toString.call(this)==='[object Date]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem regex : checked r#"var obj=new RegExp();var arr=[obj].map(function(v){return this===v&&this instanceof RegExp&&Object.prototype.toString.call(this)==='[object RegExp]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem regex_wrong : checked r#"var obj=new RegExp();var arr=[obj].map(function(v){return this===v&&this instanceof RegExp&&Object.prototype.toString.call(this)==='[object RegExp]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem range_error : checked r#"var obj=new RangeError();var arr=[obj].map(function(v){return this===v&&this instanceof Error&&Object.prototype.toString.call(this)==='[object Error]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem range_error_wrong : checked r#"var obj=new RangeError();var arr=[obj].map(function(v){return this===v&&this instanceof Error&&Object.prototype.toString.call(this)==='[object Error]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem eval_error : checked r#"var obj=new EvalError();var arr=[obj].map(function(v){return this===v&&this instanceof EvalError&&Object.prototype.toString.call(this)==='[object Error]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem eval_error_wrong : checked r#"var obj=new EvalError();var arr=[obj].map(function(v){return this===v&&this instanceof EvalError&&Object.prototype.toString.call(this)==='[object Error]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem function_value : checked r#"var obj=function(a,b){return a+b;};var arr=[obj].map(function(v){return this===v&&this instanceof Function&&Object.prototype.toString.call(this)==='[object Function]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem function_value_wrong : checked r#"var obj=function(a,b){return a+b;};var arr=[obj].map(function(v){return this===v&&this instanceof Function&&Object.prototype.toString.call(this)==='[object Function]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem number_object : checked r#"var obj=new Number(73);var arr=[obj].map(function(v){return this===v&&this instanceof Number&&Object.prototype.toString.call(this)==='[object Number]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem number_object_wrong : checked r#"var obj=new Number(73);var arr=[obj].map(function(v){return this===v&&this instanceof Number&&Object.prototype.toString.call(this)==='[object Number]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem empty_array : checked r#"var obj=[];var arr=[obj].map(function(v){return this===v&&this instanceof Array&&Object.prototype.toString.call(this)==='[object Array]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem empty_array_wrong : checked r#"var obj=[];var arr=[obj].map(function(v){return this===v&&this instanceof Array&&Object.prototype.toString.call(this)==='[object Array]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem empty_object : checked r#"var obj={};var arr=[obj].map(function(v){return this===v&&this instanceof Object&&Object.prototype.toString.call(this)==='[object Object]';},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem empty_object_wrong : checked r#"var obj={};var arr=[obj].map(function(v){return this===v&&this instanceof Object&&Object.prototype.toString.call(this)==='[object Object]';},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem math : checked r#"var obj=Math;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem math_wrong : checked r#"var obj=Math;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem json : checked r#"var obj=JSON;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem json_wrong : checked r#"var obj=JSON;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem eval_reference : checked r#"var obj=eval;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem eval_reference_wrong : checked r#"var obj=eval;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem global_this : checked r#"var obj=this;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],true);"# = some true := by kernel_rfl

theorem global_this_wrong : checked r#"var obj=this;var arr=[4].map(function(){return this===obj;},obj);assert.sameValue(arr[0],false);"# = some false := by kernel_rfl

theorem actuals_no_formals : checked r#"var arr=[2,,7];var a=arr.map(function(){return arguments[2][arguments[1]];});assert.sameValue(a[2],7);"# = some true := by kernel_rfl

theorem actuals_no_formals_wrong : checked r#"var arr=[2,,7];var a=arr.map(function(){return arguments[2][arguments[1]];});assert.sameValue(a[2],2);"# = some false := by kernel_rfl

theorem extra_formal : checked r#"var arr=[0];var a=arr.map(function(a,b,x,y){return y;});assert.sameValue(a[0],undefined);"# = some true := by kernel_rfl

theorem extra_formal_wrong : checked r#"var arr=[0];var a=arr.map(function(a,b,x,y){return y;});assert.sameValue(a[0],0);"# = some false := by kernel_rfl

theorem declared_length : checked r#"function callbackfn(a,b){return arguments.length;}var arr=[0].map(callbackfn);assert.sameValue(callbackfn.length,2);assert.sameValue(arr[0],3);"# = some true := by kernel_rfl

theorem declared_length_wrong : checked r#"function callbackfn(a,b){return arguments.length;}var arr=[0].map(callbackfn);assert.sameValue(callbackfn.length,2);assert.sameValue(arr[0],2);"# = some false := by kernel_rfl

theorem same_contents_fresh_record : checked r#"var arr=[0,0].map(function(){return arguments;});var a=arr[0];var b=arr[1];assert.sameValue(a[2],b[2]);assert.notSameValue(a,b);assert.sameValue(b[1],1);"# = some true := by kernel_rfl

theorem same_contents_fresh_record_wrong : checked r#"var arr=[0,0].map(function(){return arguments;});var a=arr[0];var b=arr[1];assert.sameValue(a[2],b[2]);assert.notSameValue(a,b);assert.sameValue(b[1],0);"# = some false := by kernel_rfl

theorem empty_constructor : checked r#"function foo(){}foo.prototype.res=1;var f=new foo();foo.res=77;var a=[0].map(function(){return this.res;},f);assert.sameValue(a[0],1);"# = some true := by kernel_rfl

theorem empty_constructor_wrong : checked r#"function foo(){}foo.prototype.res=1;var f=new foo();foo.res=77;var a=[0].map(function(){return this.res;},f);assert.sameValue(a[0],77);"# = some false := by kernel_rfl

theorem shadow_inherited : checked r#"function foo(){}foo.prototype.res=5;var f=new foo();f.res=6;var a=[0].map(function(){return this.res;},f);assert.sameValue(a[0],6);"# = some true := by kernel_rfl

theorem shadow_inherited_wrong : checked r#"function foo(){}foo.prototype.res=5;var f=new foo();f.res=6;var a=[0].map(function(){return this.res;},f);assert.sameValue(a[0],5);"# = some false := by kernel_rfl

theorem inert_function_array : checked r#"var obj=function(a,b){return a+b;};obj[0]=17;obj[1]=3;obj[2]=9;var a=Array.prototype.reduce.call(obj,function(a,b){return a+b;});assert.sameValue(a,20);"# = some true := by kernel_rfl

theorem inert_function_array_wrong : checked r#"var obj=function(a,b){return a+b;};obj[0]=17;obj[1]=3;obj[2]=9;var a=Array.prototype.reduce.call(obj,function(a,b){return a+b;});assert.sameValue(a,29);"# = some false := by kernel_rfl

theorem fresh_not_same : checked r#"var obj=new RegExp();var a=[obj].map(function(v){return v===this;},new RegExp());assert.sameValue(a[0],false);"# = some true := by kernel_rfl

theorem fresh_not_same_wrong : checked r#"var obj=new RegExp();var a=[obj].map(function(v){return v===this;},new RegExp());assert.sameValue(a[0],true);"# = some false := by kernel_rfl

theorem borrowed_date : checked r#"var obj=new Date(0);obj.length=3;obj[2]=9;var a=Array.prototype.map.call(obj,function(){return arguments[2];});assert.sameValue(a[2],obj);"# = some true := by kernel_rfl

theorem borrowed_date_wrong : checked r#"var obj=new Date(0);obj.length=3;obj[2]=9;var a=Array.prototype.map.call(obj,function(){return arguments[2];});assert.sameValue(a[2],undefined);"# = some false := by kernel_rfl

theorem captured_alias : checked r#"var obj=(function(){return arguments;}(3,7));var a=Array.prototype.reduce.call(obj,function(a,b){return a+b;});assert.sameValue(a,10);"# = some true := by kernel_rfl

theorem captured_alias_wrong : checked r#"var obj=(function(){return arguments;}(3,7));var a=Array.prototype.reduce.call(obj,function(a,b){return a+b;});assert.sameValue(a,7);"# = some false := by kernel_rfl

theorem arguments_length : checked r#"var arg;(function fun(){arg=arguments;}(1,5));arg[2]=8;var arr=Array.prototype.filter.call(arg,function(){return true;});assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem arguments_length_wrong : checked r#"var arg;(function fun(){arg=arguments;}(1,5));arg[2]=8;var arr=Array.prototype.filter.call(arg,function(){return true;});assert.sameValue(arr.length,3);"# = some false := by kernel_rfl

theorem anonymous_tag : checked r#"var a=[1].map(function(){return Object.prototype.toString.call(arguments);});assert.sameValue(a[0],'[object Arguments]');"# = some true := by kernel_rfl

theorem anonymous_tag_wrong : checked r#"var a=[1].map(function(){return Object.prototype.toString.call(arguments);});assert.sameValue(a[0],'[object Array]');"# = some false := by kernel_rfl

theorem alias_this : checked r#"var obj={threshold:13};var a=[1].map(function(){return this.threshold;},obj);assert.sameValue(a[0],13);"# = some true := by kernel_rfl

theorem alias_this_wrong : checked r#"var obj={threshold:13};var a=[1].map(function(){return this.threshold;},obj);assert.sameValue(a[0],undefined);"# = some false := by kernel_rfl

theorem lexical_shadow : checked r#"var obj=0;function callbackfn(obj){return obj;}var a=[14].map(callbackfn);assert.sameValue(obj,0);assert.sameValue(a[0],14);"# = some true := by kernel_rfl

theorem lexical_shadow_wrong : checked r#"var obj=0;function callbackfn(obj){return obj;}var a=[14].map(callbackfn);assert.sameValue(obj,0);assert.sameValue(a[0],0);"# = some false := by kernel_rfl

theorem early_return : checked r#"var called=0;var arr=[1,4].map(function(v){if(v===1)return;called++;return v;});assert.sameValue(arr[0],undefined);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem early_return_wrong : checked r#"var called=0;var arr=[1,4].map(function(v){if(v===1)return;called++;return v;});assert.sameValue(arr[0],undefined);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem false_conjunction : checked r#"var a=[1].map(function(){return 0&&arguments[9][1]===0;});assert.sameValue(a[0],0);"# = some true := by kernel_rfl

theorem false_conjunction_wrong : checked r#"var a=[1].map(function(){return 0&&arguments[9][1]===0;});assert.sameValue(a[0],false);"# = some false := by kernel_rfl

theorem capture_receiver : checked r#"var arr=[12];var o=arr.reduce(function(){return arguments;},6);assert.sameValue(o.length,4);assert.sameValue(o[0],6);assert.sameValue(o[1],12);assert.sameValue(o[2],0);assert.sameValue(o[3],arr);"# = some true := by kernel_rfl

theorem capture_receiver_wrong : checked r#"var arr=[12];var o=arr.reduce(function(){return arguments;},6);assert.sameValue(o.length,4);assert.sameValue(o[0],6);assert.sameValue(o[1],12);assert.sameValue(o[2],0);assert.sameValue(o[3],undefined);"# = some false := by kernel_rfl

theorem right_accumulator : checked r#"var arr=[2,7,,3];var a=arr.reduceRight(function(){return arguments[0]+arguments[2];},4);assert.sameValue(a,8);"# = some true := by kernel_rfl

theorem right_accumulator_wrong : checked r#"var arr=[2,7,,3];var a=arr.reduceRight(function(){return arguments[0]+arguments[2];},4);assert.sameValue(a,7);"# = some false := by kernel_rfl

theorem missing_fold_seed : checked r#"var called=0;var a=[,12,,5].reduce(function(x,y,i){called++;return x+i;});assert.sameValue(called,1);assert.sameValue(a,15);"# = some true := by kernel_rfl

theorem missing_fold_seed_wrong : checked r#"var called=0;var a=[,12,,5].reduce(function(x,y,i){called++;return x+i;});assert.sameValue(called,1);assert.sameValue(a,12);"# = some false := by kernel_rfl

theorem predicate_frame : checked r#"var called=0;var arr=[1,,7];arr.forEach(function(){called++;});assert.sameValue(called,2);"# = some true := by kernel_rfl

theorem predicate_frame_wrong : checked r#"var called=0;var arr=[1,,7];arr.forEach(function(){called++;});assert.sameValue(called,3);"# = some false := by kernel_rfl

theorem predicate_find : checked r#"var arr=[11,1,8];assert.sameValue(arr.find(function(){return arguments[0]>4;}),11);"# = some true := by kernel_rfl

theorem predicate_find_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.find(function(){return arguments[0]>4;}),8);"# = some false := by kernel_rfl

theorem predicate_findIndex : checked r#"var arr=[11,1,8];assert.sameValue(arr.findIndex(function(){return arguments[0]>4;}),0);"# = some true := by kernel_rfl

theorem predicate_findIndex_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.findIndex(function(){return arguments[0]>4;}),2);"# = some false := by kernel_rfl

theorem predicate_findLast : checked r#"var arr=[11,1,8];assert.sameValue(arr.findLast(function(){return arguments[0]>4;}),8);"# = some true := by kernel_rfl

theorem predicate_findLast_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.findLast(function(){return arguments[0]>4;}),11);"# = some false := by kernel_rfl

theorem predicate_findLastIndex : checked r#"var arr=[11,1,8];assert.sameValue(arr.findLastIndex(function(){return arguments[0]>4;}),2);"# = some true := by kernel_rfl

theorem predicate_findLastIndex_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.findLastIndex(function(){return arguments[0]>4;}),0);"# = some false := by kernel_rfl

theorem predicate_every : checked r#"var arr=[11,1,8];assert.sameValue(arr.every(function(){return arguments[0]>4;}),false);"# = some true := by kernel_rfl

theorem predicate_every_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.every(function(){return arguments[0]>4;}),true);"# = some false := by kernel_rfl

theorem predicate_some : checked r#"var arr=[11,1,8];assert.sameValue(arr.some(function(){return arguments[0]>4;}),true);"# = some true := by kernel_rfl

theorem predicate_some_wrong : checked r#"var arr=[11,1,8];assert.sameValue(arr.some(function(){return arguments[0]>4;}),false);"# = some false := by kernel_rfl

theorem find_hole : checked r#"var arr=[4,,9];assert.sameValue(arr.findIndex(function(){return arguments[0]===undefined;}),1);"# = some true := by kernel_rfl

theorem find_hole_wrong : checked r#"var arr=[4,,9];assert.sameValue(arr.findIndex(function(){return arguments[0]===undefined;}),-1);"# = some false := by kernel_rfl

theorem sparse_filter : checked r#"var arr=[4,,9];var a=arr.filter(function(){return arguments[0]===undefined;});assert.sameValue(a.length,0);"# = some true := by kernel_rfl

theorem sparse_filter_wrong : checked r#"var arr=[4,,9];var a=arr.filter(function(){return arguments[0]===undefined;});assert.sameValue(a.length,1);"# = some false := by kernel_rfl

theorem outer_function : checked r#"var a=[3].map(callbackfn);function callbackfn(x){return x+7;}assert.sameValue(a[0],10);"# = some true := by kernel_rfl

theorem outer_function_wrong : checked r#"var a=[3].map(callbackfn);function callbackfn(x){return x+7;}assert.sameValue(a[0],3);"# = some false := by kernel_rfl

theorem intrinsic_nonarray : checked r#"var a=Array.prototype.map.call('az',function(v){return v;});assert.sameValue(a[1],'z');"# = some true := by kernel_rfl

theorem intrinsic_nonarray_wrong : checked r#"var a=Array.prototype.map.call('az',function(v){return v;});assert.sameValue(a[1],'a');"# = some false := by kernel_rfl

theorem strict_zero_equality : checked r#"var a=[-0].map(function(v){return v===0;});assert.sameValue(a[0],true);"# = some true := by kernel_rfl

theorem strict_zero_equality_wrong : checked r#"var a=[-0].map(function(v){return v===0;});assert.sameValue(a[0],false);"# = some false := by kernel_rfl

theorem strict_nan_inequality : checked r#"var a=[NaN].map(function(v){return v===v;});assert.sameValue(a[0],false);"# = some true := by kernel_rfl

theorem strict_nan_inequality_wrong : checked r#"var a=[NaN].map(function(v){return v===v;});assert.sameValue(a[0],true);"# = some false := by kernel_rfl

end JsProof.Test262.FrameScripts.Controls

#print axioms JsProof.Test262.FrameScripts.Controls.payload_bool_false
#print axioms JsProof.Test262.FrameScripts.Controls.payload_bool_false_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_number_zero
#print axioms JsProof.Test262.FrameScripts.Controls.payload_number_zero_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_numeric
#print axioms JsProof.Test262.FrameScripts.Controls.payload_numeric_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_nan
#print axioms JsProof.Test262.FrameScripts.Controls.payload_nan_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_text
#print axioms JsProof.Test262.FrameScripts.Controls.payload_text_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_empty
#print axioms JsProof.Test262.FrameScripts.Controls.payload_empty_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.payload_infinite
#print axioms JsProof.Test262.FrameScripts.Controls.payload_infinite_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.date
#print axioms JsProof.Test262.FrameScripts.Controls.date_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.regex
#print axioms JsProof.Test262.FrameScripts.Controls.regex_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.range_error
#print axioms JsProof.Test262.FrameScripts.Controls.range_error_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.eval_error
#print axioms JsProof.Test262.FrameScripts.Controls.eval_error_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.function_value
#print axioms JsProof.Test262.FrameScripts.Controls.function_value_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.number_object
#print axioms JsProof.Test262.FrameScripts.Controls.number_object_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.empty_array
#print axioms JsProof.Test262.FrameScripts.Controls.empty_array_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.empty_object
#print axioms JsProof.Test262.FrameScripts.Controls.empty_object_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.math
#print axioms JsProof.Test262.FrameScripts.Controls.math_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.json
#print axioms JsProof.Test262.FrameScripts.Controls.json_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.eval_reference
#print axioms JsProof.Test262.FrameScripts.Controls.eval_reference_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.global_this
#print axioms JsProof.Test262.FrameScripts.Controls.global_this_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.actuals_no_formals
#print axioms JsProof.Test262.FrameScripts.Controls.actuals_no_formals_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.extra_formal
#print axioms JsProof.Test262.FrameScripts.Controls.extra_formal_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.declared_length
#print axioms JsProof.Test262.FrameScripts.Controls.declared_length_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.same_contents_fresh_record
#print axioms JsProof.Test262.FrameScripts.Controls.same_contents_fresh_record_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.empty_constructor
#print axioms JsProof.Test262.FrameScripts.Controls.empty_constructor_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.shadow_inherited
#print axioms JsProof.Test262.FrameScripts.Controls.shadow_inherited_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.inert_function_array
#print axioms JsProof.Test262.FrameScripts.Controls.inert_function_array_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.fresh_not_same
#print axioms JsProof.Test262.FrameScripts.Controls.fresh_not_same_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.borrowed_date
#print axioms JsProof.Test262.FrameScripts.Controls.borrowed_date_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.captured_alias
#print axioms JsProof.Test262.FrameScripts.Controls.captured_alias_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.arguments_length
#print axioms JsProof.Test262.FrameScripts.Controls.arguments_length_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.anonymous_tag
#print axioms JsProof.Test262.FrameScripts.Controls.anonymous_tag_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.alias_this
#print axioms JsProof.Test262.FrameScripts.Controls.alias_this_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.lexical_shadow
#print axioms JsProof.Test262.FrameScripts.Controls.lexical_shadow_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.early_return
#print axioms JsProof.Test262.FrameScripts.Controls.early_return_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.false_conjunction
#print axioms JsProof.Test262.FrameScripts.Controls.false_conjunction_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.capture_receiver
#print axioms JsProof.Test262.FrameScripts.Controls.capture_receiver_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.right_accumulator
#print axioms JsProof.Test262.FrameScripts.Controls.right_accumulator_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.missing_fold_seed
#print axioms JsProof.Test262.FrameScripts.Controls.missing_fold_seed_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_frame
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_frame_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_find
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_find_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findIndex
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findIndex_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findLast
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findLast_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findLastIndex
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_findLastIndex_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_every
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_every_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_some
#print axioms JsProof.Test262.FrameScripts.Controls.predicate_some_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.find_hole
#print axioms JsProof.Test262.FrameScripts.Controls.find_hole_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.sparse_filter
#print axioms JsProof.Test262.FrameScripts.Controls.sparse_filter_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.outer_function
#print axioms JsProof.Test262.FrameScripts.Controls.outer_function_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.intrinsic_nonarray
#print axioms JsProof.Test262.FrameScripts.Controls.intrinsic_nonarray_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.strict_zero_equality
#print axioms JsProof.Test262.FrameScripts.Controls.strict_zero_equality_wrong
#print axioms JsProof.Test262.FrameScripts.Controls.strict_nan_inequality
#print axioms JsProof.Test262.FrameScripts.Controls.strict_nan_inequality_wrong
