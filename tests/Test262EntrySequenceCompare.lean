import Test262Reflexivity
import Lean.Elab.Term
import Test262SearchTrace
import Test262EntrySequence

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "entrySequenceControl%" filename:str : term => do
  let body := filename.getString
  let .ok source := SearchEffects.prepare body | throwError "invalid update"
  let .ok masked := Lex.prepare source | throwError "invalid token"
  let some stripped := Assignments.stripComments masked.1 | throwError "invalid comment"
  let some rewritten := Arrow.prepare stripped | throwError "invalid assignment"
  let .ok plain := Source.lexAll rewritten | throwError "unsupported token"
  let .ok ts := Lex.restore masked.2 plain | throwError "invalid restoration"
  let some program := EntrySequence.parse ts | throwError "unsupported entry sequence script"
  let trace : SearchTrace EntrySequence.Code :=
    ⟨source,masked,stripped,rewritten,plain,ts,program⟩
  return Lean.ShareCommon.shareCommon (Lean.toExpr trace)

namespace JsProof.Test262.EntrySequence.Compare.trace_advance

def body := r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#
def proposal : SearchTrace EntrySequence.Code := entrySequenceControl% r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#

theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : EntrySequence.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : EntrySequence.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem actual : EntrySequence.check .both true proposal.statements = true := by kernel_rfl
theorem checked : ∃ ts p, EntrySequence.lexAll body = .ok ts ∧ EntrySequence.parse ts = some p ∧
    EntrySequence.check .both true p = true := ⟨_,_,lex,parse,actual⟩

#print axioms JsProof.Test262.EntrySequence.Compare.trace_advance.checked
end JsProof.Test262.EntrySequence.Compare.trace_advance

namespace JsProof.Test262.EntrySequence.Compare.out_of_order

def body := r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','cu!','bu?','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#
def proposal : SearchTrace EntrySequence.Code := entrySequenceControl% r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','cu!','bu?','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#

theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : EntrySequence.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : EntrySequence.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem actual : EntrySequence.check .both true proposal.statements = false := by kernel_rfl
theorem checked : ∃ ts p, EntrySequence.lexAll body = .ok ts ∧ EntrySequence.parse ts = some p ∧
    EntrySequence.check .both true p = false := ⟨_,_,lex,parse,actual⟩

#print axioms JsProof.Test262.EntrySequence.Compare.out_of_order.checked
end JsProof.Test262.EntrySequence.Compare.out_of_order

namespace JsProof.Test262.EntrySequence.Compare.final_call

def body := r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!',],'trace');assert.sameValue(obj['u0'],'u1');"#
def proposal : SearchTrace EntrySequence.Code := entrySequenceControl% r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!',],'trace');assert.sameValue(obj['u0'],'u1');"#

theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : EntrySequence.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : EntrySequence.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem actual : EntrySequence.check .both true proposal.statements = false := by kernel_rfl
theorem checked : ∃ ts p, EntrySequence.lexAll body = .ok ts ∧ EntrySequence.parse ts = some p ∧
    EntrySequence.check .both true p = false := ⟨_,_,lex,parse,actual⟩

#print axioms JsProof.Test262.EntrySequence.Compare.final_call.checked
end JsProof.Test262.EntrySequence.Compare.final_call

namespace JsProof.Test262.EntrySequence.Compare.wrong_key

def body := r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'2';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#
def proposal : SearchTrace EntrySequence.Code := entrySequenceControl% r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'2';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"#

theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : EntrySequence.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : EntrySequence.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem actual : EntrySequence.check .both true proposal.statements = false := by kernel_rfl
theorem checked : ∃ ts p, EntrySequence.lexAll body = .ok ts ∧ EntrySequence.parse ts = some p ∧
    EntrySequence.check .both true p = false := ⟨_,_,lex,parse,actual⟩

#print axioms JsProof.Test262.EntrySequence.Compare.wrong_key.checked
end JsProof.Test262.EntrySequence.Compare.wrong_key

namespace JsProof.Test262.EntrySequence.Compare.wrong_second

def body := r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else if(k===1){
++k;return {done:false,value:unit('v'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1','av.','bv?','cu!','step2',],'trace');assert.sameValue(obj['u0'],'u1');assert.sameValue(obj['v0'],'v1');"#
def proposal : SearchTrace EntrySequence.Code := entrySequenceControl% r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else if(k===1){
++k;return {done:false,value:unit('v'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1','av.','bv?','cu!','step2',],'trace');assert.sameValue(obj['u0'],'u1');assert.sameValue(obj['v0'],'v1');"#

theorem normalized : SearchEffects.prepare body = .ok proposal.normalized := by kernel_rfl
theorem mask : Lex.prepare proposal.normalized = .ok proposal.masked := by kernel_rfl
theorem clean : Assignments.stripComments proposal.masked.1 = some proposal.stripped := by kernel_rfl
theorem rewrite : Arrow.prepare proposal.stripped = some proposal.rewritten := by kernel_rfl
theorem plain : Source.lexAll proposal.rewritten = .ok proposal.plain := by kernel_rfl
theorem restored : Lex.restore proposal.masked.2 proposal.plain = .ok proposal.tokens := by kernel_rfl
theorem lex : EntrySequence.lexAll body = .ok proposal.tokens :=
  EntrySequence.lex_stages normalized mask clean rewrite plain restored
theorem parse : EntrySequence.parse proposal.tokens = some proposal.statements := by kernel_rfl
theorem actual : EntrySequence.check .both true proposal.statements = false := by kernel_rfl
theorem checked : ∃ ts p, EntrySequence.lexAll body = .ok ts ∧ EntrySequence.parse ts = some p ∧
    EntrySequence.check .both true p = false := ⟨_,_,lex,parse,actual⟩

#print axioms JsProof.Test262.EntrySequence.Compare.wrong_second.checked
end JsProof.Test262.EntrySequence.Compare.wrong_second
