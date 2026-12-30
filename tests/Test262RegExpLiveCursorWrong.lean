import Test262RegExpLiveCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiveCursor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLiveCursor.lexAll s | none
  let c ← RegExpLiveCursor.parse ts
  return RegExpLiveCursor.check c

theorem stale_code : checked r#"for(var mode of ["y"]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,false);}"# = some false := by kernel_rfl
theorem stale_flag : checked r#"for(var mode of [""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}var r=new RegExp("p","");r.lastIndex={valueOf(){r.compile("k","g");return 0;}};r[Symbol.match]("kk");assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl
theorem stale_index : checked r#"for(var mode of ["y"]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.replace]("k","ok");assert.sameValue(got,"ok");}var r=new RegExp("p","y");r.lastIndex={valueOf(){r.compile("z","");r.lastIndex=11;return 204;}};r[Symbol.replace]("z","ok");assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl
theorem suppressed : checked r#"for(var mode of [""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.replace]("k","ok");assert.sameValue(got,"k");}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLiveCursor.Wrong.stale_code
#print axioms JsProof.Test262.RegExpLiveCursor.Wrong.stale_flag
#print axioms JsProof.Test262.RegExpLiveCursor.Wrong.stale_index
#print axioms JsProof.Test262.RegExpLiveCursor.Wrong.suppressed

end JsProof.Test262.RegExpLiveCursor.Wrong
