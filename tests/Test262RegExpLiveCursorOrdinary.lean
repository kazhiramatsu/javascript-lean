import Test262RegExpLiveCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiveCursor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLiveCursor.lexAll s | none
  let c ← RegExpLiveCursor.parse ts
  return RegExpLiveCursor.check c

theorem repeat_capture : checked r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}var r=new RegExp("p","");r.lastIndex={valueOf(){r.compile("k","g");return 0;}};r[Symbol.match]("kk");assert.sameValue(r.lastIndex,1);var r=new RegExp("p","y");r.lastIndex={valueOf(){r.compile("z","");r.lastIndex=11;return 204;}};r[Symbol.match]("z");assert.sameValue(r.lastIndex,11);var r=new RegExp("p","y");r.lastIndex={valueOf(){r.compile("k","");r.lastIndex=12;return 520;}};r[Symbol.match]("z");assert.sameValue(r.lastIndex,12);var r=new RegExp("p","");r.lastIndex={valueOf(){r.compile("z","y");r.lastIndex=0;return 1;}};r[Symbol.match]("xz");assert.sameValue(r.lastIndex,2);"# = some true := by kernel_rfl
theorem replaced : checked r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.replace]("k","ok");assert.sameValue(got,"ok");}var r=new RegExp("p","");r.lastIndex={valueOf(){r.compile("k","g");return 0;}};r[Symbol.replace]("kk","ok");assert.sameValue(r.lastIndex,1);"# = some true := by kernel_rfl
theorem no_match : checked r#"for(var mode of [""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("c");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,false);}"# = some true := by kernel_rfl
theorem removed : checked r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.replace]("k","ok");assert.sameValue(got,"ok");}var r=new RegExp("p","y");r.lastIndex={valueOf(){r.compile("z","");r.lastIndex=11;return 204;}};r[Symbol.replace]("z","ok");assert.sameValue(r.lastIndex,11);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLiveCursor.Ordinary.repeat_capture
#print axioms JsProof.Test262.RegExpLiveCursor.Ordinary.replaced
#print axioms JsProof.Test262.RegExpLiveCursor.Ordinary.no_match
#print axioms JsProof.Test262.RegExpLiveCursor.Ordinary.removed

end JsProof.Test262.RegExpLiveCursor.Ordinary
