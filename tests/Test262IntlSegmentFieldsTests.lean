import Test262IntlSegmentFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.IntlSegmentFields.Controls
open Values Objects Intl.SegmentWalk

def input : Text := [0xd83d,0xde00,0x20,0x20]
def a : List Piece := [⟨0xd83d,[0xde00],true⟩,⟨0x20,[0x20],false⟩]
def b : List Piece := [⟨0xd83d,[0xde00,0x20,0x20],false⟩]
example : Inspected .word input a := inspected _ (valid (by kernel_rfl)) _ rfl
example : Inspected .word input b := inspected _ (valid (by kernel_rfl)) _ rfl
example : Inspected .grapheme input a := inspected _ (valid (by kernel_rfl)) _ rfl
example : verify ⟨.queries false,[]⟩ = false := rfl
example : verify ⟨.iteration .sentence,[[]]⟩ = false := rfl
example : verify ⟨.iteration .grapheme,[[0x10000]]⟩ = false := by kernel_rfl

def accepted (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def ordinary := "const other_granularities=[undefined,'grapheme','sentence'];const inputs=['ä🌾',];other_granularities.forEach(function(granularity){const segmenter=new Intl.Segmenter(undefined,{granularity});inputs.forEach(function(input){const segment=segmenter.segment(input);for(let index=0;index<input.length;index++){const result=segment.containing(index);const msg=`granularity: ${granularity} input: ${input} containing(${index})`;assert.sameValue(true,result.index>=0,`${msg} index >= 0`);assert.sameValue(true,result.index<input.length,`${msg} index`);assert.sameValue('string',typeof result.input,`${msg} input`);assert.sameValue(undefined,result.isWordLike,`${msg} isWordLike should be undefined`);assert.compareArray(Object.getOwnPropertyNames(result),['segment','index','input']);}});});"
def words := "const inputs=['雪🙃',];const granularity='word';const segmenter=new Intl.Segmenter(undefined,{granularity});inputs.forEach(function(input){const segment=segmenter.segment(input);for(let index=0;index<input.length;index++){const result=segment.containing(index);const msg='granularity: '+granularity+' input: '+input+' containing('+index+') ';assert.sameValue(true,result.index>=0,msg+'index >= 0');assert.sameValue(true,result.index<input.length,msg+'index < '+input.length);assert.sameValue('string',typeof result.input,msg+'input');assert.sameValue('boolean',typeof result.isWordLike,msg+'isWordLike should be boolean');assert.compareArray(Object.getOwnPropertyNames(result),['segment','index','input','isWordLike']);}});"
example : accepted ordinary = true := by kernel_rfl
example : accepted words = true := by kernel_rfl
example : (lexAll "`${msg} isWordLike might be undefined`").isOk = false := by kernel_rfl

def asi (sep : String) :=
  match lexAll ("const seg=new Intl.Segmenter([],{granularity:'word'})" ++ sep ++ "for") with
  | .ok ts => (ts.reverse.head?).any (fun (t : Runtime.Token) => t.line)
  | _ => false

example : asi " /*\n*/ " = true := by kernel_rfl
example : asi " /**/ " = false := by kernel_rfl
end JsProof.Test262.IntlSegmentFields.Controls

#print axioms JsProof.Test262.IntlSegmentFields.passBoth
#print axioms JsProof.Test262.IntlSegmentFields.verified
#print axioms JsProof.Objects.Intl.SegmentWalk.recorded
