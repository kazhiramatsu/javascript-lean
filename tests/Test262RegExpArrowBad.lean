import Test262RegExpArrow
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpArrow.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_count : checked r#"let p="(?<h>.)(?<t>.)";let q="(?<p>Q)|(?<q>.)";for(let f of ["u"]){let cnt=0;let r=new RegExp(p,f);let t="WX".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue("W",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue("XW",t);assert.sameValue(cnt,2);let z=new RegExp(q,f);assert.sameValue("undefined","Q".replace(z,(m,a,b,k,s,g)=>g.q));}"# = some false := by kernel_rfl

theorem bad_result : checked r#"let p="(?<h>.)(?<t>.)";let q="(?<p>Q)|(?<q>.)";for(let f of ["u"]){let cnt=0;let r=new RegExp(p,f);let t="WX".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue("W",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue("WX",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue("undefined","Q".replace(z,(m,a,b,k,s,g)=>g.q));}"# = some false := by kernel_rfl

theorem bad_offset : checked r#"let p="(?<h>.)(?<t>.)";let q="(?<p>Q)|(?<q>.)";for(let f of ["g"]){let cnt=0;let r=new RegExp(p,f);let t="WX7P".replace(r,(m,a,b,k,s,g)=>{if(cnt==0){assert.sameValue("W",a);}else if(cnt==1){assert.sameValue("P",g.t);assert.sameValue(1,k);}else{assertUnreachable();}cnt++;return `${g.t}${g.h}`;});assert.sameValue("XWP7",t);assert.sameValue(cnt,2);let z=new RegExp(q,f);assert.sameValue("undefined","Q".replace(z,(m,a,b,k,s,g)=>g.q));}"# = some false := by kernel_rfl

theorem bad_convert : checked r#"let p="(?<h>.)(?<t>.)";let q="(?<p>Q)|(?<q>.)";for(let f of ["u"]){let cnt=0;let r=new RegExp(p,f);let t="WX".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue("W",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue("XW",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue("","Q".replace(z,(m,a,b,k,s,g)=>g.q));}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpArrow.Controls

#print axioms JsProof.Test262.RegExpArrow.Controls.bad_count
#print axioms JsProof.Test262.RegExpArrow.Controls.bad_result
#print axioms JsProof.Test262.RegExpArrow.Controls.bad_offset
#print axioms JsProof.Test262.RegExpArrow.Controls.bad_convert
