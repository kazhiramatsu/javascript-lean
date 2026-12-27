import Test262StringSubstrReference
import Test262Reflexivity

/-! The boundaries test individual syntactic roles. No failure to
recognize a fragment is taken as a claim about its execution. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSubstrReference.Boundary

private def admits (read : List Lex.Kind → Option α) (s : String) : Bool :=
  match StringSubstrScan.initial s.utf8ByteSize s with
  | some ts => (read (ts.map Lex.Token.kind)).isSome
  | none => false

theorem excluded_shadow_math : admits Parser.integerHelper
    r#"function whole(Math){assert.sameValue(typeof Math,'number');
return Number.isNaN(Math)?0:Math.trunc(Math);}"# = false := by kernel_rfl

theorem excluded_newline : admits Parser.integerHelper
    r#"function whole(q){assert.sameValue(typeof q,'number');
return/*
*/Number.isNaN(q)?0:Math.trunc(q);}"# = false := by kernel_rfl

theorem excluded_truncation : admits Parser.integerHelper
    r#"function whole(q){assert.sameValue(typeof q,'number');
return Number.isNaN(q)?0:Math.floor(q);}"# = false := by kernel_rfl

theorem excluded_is_strict : admits (Parser.clampStart [] "whole" "j" "count")
    r#"let a=whole(j);
if(a==-Infinity){a=0;}else if(a<0){a=Math.max(count+a,0);}else{a=Math.min(a,count)}
assert(0<=a&&a<=count);"# = false := by kernel_rfl

theorem excluded_wrong_bound : admits (Parser.clampStart [] "whole" "j" "count")
    r#"let a=whole(j);
if(a===-Infinity){a=0;}else if(a<0){a=Math.max(count+a,0);}else{a=Math.min(a,count)}
assert(0<=a&&a<count);"# = false := by kernel_rfl

theorem excluded_unbounded_end : admits (Parser.clampEnd [] "whole" "k" "count" "a")
    r#"let b=k===undefined?count:whole(k);
b=Math.min(Math.max(b,0),count);assert(0<=b&&b<=count);
let z=a+b;assert(a<=z&&z<=count);"# = false := by kernel_rfl

theorem excluded_undef_case : admits (Parser.clampEnd [] "whole" "k" "count" "a")
    r#"let b=k===undefined?0:whole(k);
b=Math.min(Math.max(b,0),count);assert(0<=b&&b<=count);
let z=Math.min(a+b,count);assert(a<=z&&z<=count);"# = false := by kernel_rfl

theorem excluded_stale_index : admits (Parser.segment [] "t" "a" "z")
    r#"let out=t.substring(a,z);assert.sameValue(out.length,z-a);
for(let r=0;r<out.length;++r){assert.sameValue(out[r],t[r]);}return out;}"# = false := by kernel_rfl

theorem excluded_wrong_phase : admits (Parser.segment [] "t" "a" "z")
    r#"let out=t.substr(a,z);assert.sameValue(out.length,z-a);
for(let r=0;r<out.length;++r){assert.sameValue(out[r],t[a+r]);}return out;}"# = false := by kernel_rfl

theorem excluded_elided : admits (Parser.sequence ["part","whole"])
    r#"const bases=[2,,];
const posneg=[...bases,...bases.map(item=>-item)];
const points=[...posneg,...posneg.map(n=>n+0.5),-Infinity,Infinity,NaN];"# = false := by kernel_rfl

theorem excluded_spaced_spread : admits (Parser.sequence ["part","whole"])
    r#"const bases=[2,];
const posneg=[. . .bases,...bases.map(item=>-item)];
const points=[...posneg,...posneg.map(n=>n+0.5),-Infinity,Infinity,NaN];"# = false := by kernel_rfl

theorem excluded_map_error : admits (Parser.sequence ["part","whole"])
    r#"const bases=[2,];
const posneg=[...bases,...bases.map(item=>-item)];
const points=[...posneg,...posneg.map(n=>n+0.3),-Infinity,Infinity,NaN];"# = false := by kernel_rfl

theorem excluded_shadow : admits (Parser.loop ["points"])
    r#"for(let points of points){"# = false := by kernel_rfl

theorem excluded_swapped : admits (Parser.compare ["word","off","width","part"] "part" "word" "off" "width")
    r#"let piece=word.substr(off,width);let other=part(word,width,off);
assert.sameValue(piece,other,`item ${word} at ${off}, count ${width}`);}}}"# = false := by kernel_rfl

theorem excluded_changed_template : admits (Parser.compare ["word","off","width","part"] "part" "word" "off" "width")
    r#"let piece=word.substr(off,width);let other=part(word,off,width);
assert.sameValue(piece,other,`item ${word} at ${off}, count ${width+1}`);}}}"# = false := by kernel_rfl

theorem excluded_fallthrough : admits (Parser.compare ["word","off","width","part"] "part" "word" "off" "width")
    r#"let piece=word.substr(off,width);let other=part(word,off,width);
assert.sameValue(piece,other,`item ${word} at ${off}, count ${width}`);}}};throw 0;"# = false := by kernel_rfl

end JsProof.Test262.StringSubstrReference.Boundary

#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_shadow_math
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_newline
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_truncation
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_is_strict
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_wrong_bound
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_unbounded_end
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_undef_case
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_stale_index
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_wrong_phase
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_elided
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_spaced_spread
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_map_error
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_swapped
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_changed_template
#print axioms JsProof.Test262.StringSubstrReference.Boundary.excluded_fallthrough
