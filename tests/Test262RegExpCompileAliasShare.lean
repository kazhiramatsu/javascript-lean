import Test262RegExpCompileAlias
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileAlias.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem share_two : checked r#"var p=/x/g,q=/y/i; p.lastIndex=4; q.lastIndex=7; var r=p.compile(q); assert.sameValue(p,r); assert.sameValue(r.lastIndex,0); assert.sameValue(q.lastIndex,7); assert.sameValue(p.test("Y"),true);"# = some true := by kernel_rfl

theorem share_self : checked r#"var a=/n/mig; var b=a; b.lastIndex=2; var c=b.compile(a); assert.sameValue(a,c); assert.sameValue(a.lastIndex,0); assert.sameValue(c.test("N"),true);"# = some true := by kernel_rfl

theorem share_rebind : checked r#"var a,b; a=/a/i; b=a.compile("b","g"); a=/a/i; a.compile("c"); assert.sameValue(b.test("b"),true); assert.sameValue(a.test("b"),false);"# = some true := by kernel_rfl

theorem share_blank : checked r#"var x; x=/xyz/i; assert.sameValue(x.compile(undefined),x); assert.sameValue(x.test(""),true); assert.sameValue(x.source,new RegExp("").source);"# = some true := by kernel_rfl

theorem share_explicit : checked r#"var a=/o/i; var v=a.compile("p",undefined); assert.sameValue(v.flags,new RegExp("p").flags); assert.sameValue(v.test("P"),false);"# = some true := by kernel_rfl

theorem share_clone : checked r#"var a=/a/; var b=a.compile(/a/g); assert.sameValue(b.toString(),new RegExp("a","g").toString()); assert.sameValue(b,a);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileAlias.Controls

#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_two
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_self
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_rebind
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_blank
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_explicit
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.share_clone
