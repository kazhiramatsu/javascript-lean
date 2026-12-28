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

theorem plain_plain : checked r#"function* pick(){
for(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="\\c"+letter;var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}
hit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);
hit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);
}"# = some true := by kernel_rfl

theorem plain_cyrillic : checked r#"function* pick(){
for(var j=0x415;j<=0x415;j++){yield String.fromCharCode(j);}
for(j=0x436;j<=0x436;j++){yield String.fromCharCode(j);}
for(j=65;j<=66;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="\\c"+letter;var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}
hit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);
hit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);
}"# = some true := by kernel_rfl

theorem plain_zero_more : checked r#"function* pick(){
for(let j=42;j<=43;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="\\c"+letter;var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}
hit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);
hit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);
}"# = some true := by kernel_rfl

theorem plain_optional : checked r#"function* pick(){
for(let j=63;j<=63;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}
yield "";}
for(let letter of pick()){
var source="\\c"+letter;var rx=new RegExp(source);
if(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);
assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}
hit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);
hit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpInvalidControl.Controls

#print axioms JsProof.Test262.RegExpInvalidControl.Controls.plain_plain
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.plain_cyrillic
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.plain_zero_more
#print axioms JsProof.Test262.RegExpInvalidControl.Controls.plain_optional
