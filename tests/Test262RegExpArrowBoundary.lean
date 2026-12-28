import Test262RegExpArrow
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArrow.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_duplicate : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,a,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_count_shadow : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,cnt,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_counter_tdz : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let cnt=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_free : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>other.q));}" = false := by kernel_rfl

theorem excluded_template : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${q.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_call : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t()}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_op : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt?,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_post_line : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt\n++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_return_line : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return\n`${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_arrow_line : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)\n=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_other_rx : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(r,(m,a,b,k,s,g)=>g.q));}" = false := by kernel_rfl

theorem excluded_tail : accepted "let p=\"(?<h>.)(?<t>.)\";let q=\"(?<p>Q)|(?<q>.)\";for(let f of [\"u\"]){let cnt=0;let r=new RegExp(p,f);let t=\"WX\".replace(r,(m,a,b,k,s,g)=>{assert.sameValue(cnt++,0);assert.sameValue(\"W\",g.h);assert.sameValue(0,k);return `${g.t}${g.h}`;});assert.sameValue(\"XW\",t);assert.sameValue(cnt,1);let z=new RegExp(q,f);assert.sameValue(\"undefined\",\"Q\".replace(z,(m,a,b,k,s,g)=>g.q));}assert(false);" = false := by kernel_rfl

end JsProof.Test262.RegExpArrow.Boundary

#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_count_shadow
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_counter_tdz
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_free
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_call
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_op
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_post_line
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_other_rx
#print axioms JsProof.Test262.RegExpArrow.Boundary.excluded_tail
