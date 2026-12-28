import Test262RegExpRecompile
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpRecompile.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem commit_locked : checked r#"var re=/old/; Object.defineProperty(re,"lastIndex",{value:9,writable:false}); assert.throws(TypeError,function(){re.compile(/hot/i);}); assert.sameValue(re.toString(),new RegExp("hot","i").toString()); assert.sameValue(re.lastIndex,9);"# = some true := by kernel_rfl

theorem commit_flags : checked r#"var q=/start/g; q.compile("new","i"); q.lastIndex=3; assert.sameValue(q.flags,new RegExp("x","i").flags); assert.sameValue(q.test("NEW"),true); assert.sameValue(q.lastIndex,3);"# = some true := by kernel_rfl

theorem commit_alias : checked r#"var a=/one/g; a.lastIndex=3; a.compile(a); assert.sameValue(a.lastIndex,0); assert.sameValue(a.test("one"),true);"# = some true := by kernel_rfl

theorem commit_units : checked r#"var u=/prior/g; u.compile("[\ud83d\udd11]","u"); assert.sameValue(u.test("\ud83d"),false); assert.sameValue(u.test("\ud83d\udd11"),true);"# = some true := by kernel_rfl

theorem commit_blank : checked r#"var u=/prior/g; u.compile(); assert.sameValue(u.source,new RegExp("").source); assert.sameValue(u.test(""),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpRecompile.Controls

#print axioms JsProof.Test262.RegExpRecompile.Controls.commit_locked
#print axioms JsProof.Test262.RegExpRecompile.Controls.commit_flags
#print axioms JsProof.Test262.RegExpRecompile.Controls.commit_alias
#print axioms JsProof.Test262.RegExpRecompile.Controls.commit_units
#print axioms JsProof.Test262.RegExpRecompile.Controls.commit_blank
