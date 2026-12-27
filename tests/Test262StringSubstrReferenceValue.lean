import Test262StringSubstrBatch
import Test262Reflexivity
import Lean.Elab.Term

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

namespace JsProof.Test262.StringSubstrReference.Controls

-- Propose tokens for the literal named below. The source equality,
-- lexical steps, parsed bindings and every seed are checked again.
open Lean Elab in
elab "substrExample%" name:ident : term => do
  let info ← getConstInfo (← resolveGlobalConstNoOverload name)
  let some (.lit (.strVal body)) := info.value? | throwError "expected a literal"
  let .ok ts := StringSubstrReference.lexAll body | throwError "unsupported token"
  let some ss := StringSubstrReference.parse ts | throwError "unsupported Annex B substr reference script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringSubstrScan.first a,StringSubstrScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

namespace value_matrix

def header := "/* synthetic Script */"
def body := r#"function whole(q){assert.sameValue(typeof q,'number');
return Number.isNaN(q)?0:Math.trunc(q);}
function part(t,j,k){assert.sameValue(typeof t,'string');
let count=t.length;let a=whole(j);
if(a===-Infinity){a=0;}else if(a<0){a=Math.max(count+a,0);}else{a=Math.min(a,count)}
assert(0<=a&&a<=count);
let b=k===undefined?count:whole(k);
b=Math.min(Math.max(b,0),count);assert(0<=b&&b<=count);
let z=Math.min(a+b,count);assert(a<=z&&z<=count);
let out=t.substring(a,z);assert.sameValue(out.length,z-a);
for(let r=0;r<out.length;++r){assert.sameValue(out[r],t[a+r]);}return out;}
const bases=[2,];
const posneg=[...bases,...bases.map(item=>-item)];
const points=[...posneg,...posneg.map(n=>n+0.5),-Infinity,Infinity,NaN];
for(let word of ['uvw']){for(let off of points){
for(let width of [...points,undefined]){
let piece=word.substr(off,width);let other=part(word,off,width);
assert.sameValue(piece,other,`item ${word} at ${off}, count ${width}`);}}}"#
def raw := header ++ body
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringSubstrReference.Program × Nat × Nat := substrExample% body
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringSubstrScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringSubstrScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringSubstrScan.first proposal.1 = proposal.2.2.1 :=
  StringSubstrScan.first_width width start
theorem right : StringSubstrScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringSubstrScan.second_offset width suffix continuation
theorem joined : StringSubstrScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringSubstrScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringSubstrScan.lex_stages splitText left right joined
theorem parse : StringSubstrReference.parse tokens = some program := by kernel_rfl
theorem evaluated : StringSubstrReference.check program = true := by
  apply StringSubstrReference.check_batch
  · kernel_rfl
  repeat
    apply StringSubstrReference.Accepted.cons
    · kernel_rfl
    · kernel_rfl
  exact .nil
theorem proved : ∀ strict, StringSubstrReference.Pass strict (script strict raw) :=
  fun strict => StringSubstrReference.pass_cut (strict := strict) bind comment lex parse evaluated

end value_matrix
#print axioms JsProof.Test262.StringSubstrReference.Controls.value_matrix.proved

namespace value_zeros

def header := "/* synthetic Script */"
def body := r#"function whole(q){assert.sameValue(typeof q,'number');
return Number.isNaN(q)?0:Math.trunc(q);}
function part(t,j,k){assert.sameValue(typeof t,'string');
let count=t.length;let a=whole(j);
if(a===-Infinity){a=0;}else if(a<0){a=Math.max(count+a,0);}else{a=Math.min(a,count);}
assert(0<=a&&a<=count);
let b=k===undefined?count:whole(k);
b=Math.min(Math.max(b,0),count);assert(0<=b&&b<=count);
let z=Math.min(a+b,count);assert(a<=z&&z<=count);
let out=t.substring(a,z);assert.sameValue(out.length,z-a);
for(let r=0;r<out.length;++r){assert.sameValue(out[r],t[a+r]);}return out;}
const bases=[0];
const posneg=[...bases,...bases.map(item=>-item)];
const points=[...posneg,...posneg.map(p=>p+0.5),-Infinity,Infinity,NaN];
for(let word of ['','\ud801\udc00']){for(let off of points){
for(let width of [...points,undefined]){
let piece=word.substr(off,width);let other=part(word,off,width);
assert.sameValue(piece,other,`item ${word} at ${off}, count ${width}`);}}}"#
def raw := header ++ body
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringSubstrReference.Program × Nat × Nat := substrExample% body
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringSubstrScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringSubstrScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringSubstrScan.first proposal.1 = proposal.2.2.1 :=
  StringSubstrScan.first_width width start
theorem right : StringSubstrScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringSubstrScan.second_offset width suffix continuation
theorem joined : StringSubstrScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringSubstrScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringSubstrScan.lex_stages splitText left right joined
theorem parse : StringSubstrReference.parse tokens = some program := by kernel_rfl
theorem evaluated : StringSubstrReference.check program = true := by
  apply StringSubstrReference.check_batch
  · kernel_rfl
  repeat
    apply StringSubstrReference.Accepted.cons
    · kernel_rfl
    · kernel_rfl
  exact .nil
theorem proved : ∀ strict, StringSubstrReference.Pass strict (script strict raw) :=
  fun strict => StringSubstrReference.pass_cut (strict := strict) bind comment lex parse evaluated

end value_zeros
#print axioms JsProof.Test262.StringSubstrReference.Controls.value_zeros.proved

end JsProof.Test262.StringSubstrReference.Controls
