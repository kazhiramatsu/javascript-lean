import Test262RegExpInvalidControl
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpInvalidControl.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem class_open : checked r#"function* pick(){
for(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="[\\c"+letter+"]";var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
if(w!==letter&&hit!==null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}
hit=rx.exec("\\")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec("c")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
}"# = some true := by kernel_rfl

theorem class_wrapped : checked r#"function* pick(){
for(let j=0;j<=1;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="[\\c"+letter+"]";var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
if(w!==letter&&hit!==null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}
hit=rx.exec("\\")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec("c")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
}"# = some true := by kernel_rfl

theorem class_slash : checked r#"function* pick(){
for(let j=47;j<=47;j++){let letter=String.fromCharCode(j);if(!letter.match(/[a\/b]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="[\\c"+letter+"]";var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
if(w!==letter&&hit!==null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}
hit=rx.exec("\\")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec("c")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
}"# = some true := by kernel_rfl

theorem class_case : checked r#"function* pick(){
for(let j=90;j<=91;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z\[]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="[\\c"+letter+"]";var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
if(w!==letter&&hit!==null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}
hit=rx.exec("\\")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
hit=rx.exec("c")
if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpInvalidControl.Controls

#print axioms JsProof.Test262.RegExpInvalidControl.Controls.class_open
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.class_wrapped
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.class_slash
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.class_case
