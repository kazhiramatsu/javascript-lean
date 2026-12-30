import Test262RegExpMatchEventsReplay
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpMatchEvents.Ordinary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Program

elab "matchEventsControlOrdinary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported tokens"
  let some p := parse ts | throwError "unsupported loop syntax"
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpSymbolSplitScan.first a,RegExpSymbolSplitScan.second a b,ts,p))

elab "matchEventsEvidenceOrdinary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported tokens"
  let some p := parse ts | throwError "unsupported loop syntax"
  Replay.evaluate p

private theorem via {s : String} {ok : Bool} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpSymbolSplitScan.first x.1 = x.2.2.1)
    (tail : RegExpSymbolSplitScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : RegExpSymbolSplitScan.combine x.2.2.1 x.2.2.2.1 = .ok x.2.2.2.2.1)
    (body : parse x.2.2.2.2.1 = some x.2.2.2.2.2)
    (evaluated : check x.2.2.2.2.2 = ok) : checked s = some ok := by
  have lexed : lexAll s = .ok x.2.2.2.2.1 := by
    unfold lexAll RegExpSymbolSplitScan.lexAll
    rw [chunks]
    exact RegExpSymbolSplitScan.lex_stages bind start tail joined
  rw [checked,lexed]
  dsimp only
  rw [body]
  exact congrArg some evaluated

private def source_matrix := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();replies=[make(["M"]),null];reads=[,,];expect=[0,,];var out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(JSON.stringify(out),`["M"]`);assert.sameValue(events,'FS'+'EC<0>'+'EC');
clear();uni=true;subj="\uD834\uDD1E\uD834";replies=[make([""]),make([""]),null];reads=[,0,2];expect=[0,2,3];out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(JSON.stringify(out),`["",""]`);assert.sameValue(events,'FSEC<0>GSEC<0>GSEC');
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
clear();replies=[null];reads=[,];expect=[0];out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(out,null);assert.sameValue(events,'FSEC');
"#
private def proposal_matrix : Snapshot := matchEventsControlOrdinary% source_matrix
theorem matrix : checked source_matrix = some true := by
  apply via proposal_matrix
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceOrdinary% source_matrix

private def source_direct_proxy := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_direct_proxy : Snapshot := matchEventsControlOrdinary% source_direct_proxy
theorem direct_proxy : checked source_direct_proxy = some true := by
  apply via proposal_direct_proxy
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceOrdinary% source_direct_proxy

private def source_empty_hit := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();uni=true;subj="\uD834\uDD1E\uD834";replies=[make([""]),make([""]),null];reads=[,0,2];expect=[0,2,3];var out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(JSON.stringify(out),`["",""]`);assert.sameValue(events,'FSEC<0>GSEC<0>GSEC');
"#
private def proposal_empty_hit : Snapshot := matchEventsControlOrdinary% source_empty_hit
theorem empty_hit : checked source_empty_hit = some true := by
  apply via proposal_empty_hit
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceOrdinary% source_empty_hit

private def source_null_answer := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();replies=[null];reads=[,];expect=[0];var out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(out,null);assert.sameValue(events,'FSEC');
"#
private def proposal_null_answer : Snapshot := matchEventsControlOrdinary% source_null_answer
theorem null_answer : checked source_null_answer = some true := by
  apply via proposal_null_answer
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceOrdinary% source_null_answer

#print axioms JsProof.Test262.RegExpMatchEvents.Ordinary.matrix
#print axioms JsProof.Test262.RegExpMatchEvents.Ordinary.direct_proxy
#print axioms JsProof.Test262.RegExpMatchEvents.Ordinary.empty_hit
#print axioms JsProof.Test262.RegExpMatchEvents.Ordinary.null_answer

end JsProof.Test262.RegExpMatchEvents.Ordinary
