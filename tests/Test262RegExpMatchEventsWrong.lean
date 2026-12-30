import Test262RegExpMatchEventsReplay
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpMatchEvents.Wrong

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Program

elab "matchEventsControlWrong%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported tokens"
  let some p := parse ts | throwError "unsupported loop syntax"
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpSymbolSplitScan.first a,RegExpSymbolSplitScan.second a b,ts,p))

elab "matchEventsEvidenceWrong%" src:ident : term => do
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

private def source_log_order := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();replies=[make(["M"]),null];reads=[,,];expect=[0,,];var out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(JSON.stringify(out),`["M"]`);assert.sameValue(events,'SF'+'EC<0>'+'EC');
"#
private def proposal_log_order : Snapshot := matchEventsControlWrong% source_log_order
theorem log_order : checked source_log_order = some false := by
  apply via proposal_log_order
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceWrong% source_log_order

private def source_not_encoded := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["w"]`);assert.sameValue(events,'FEC');
"#
private def proposal_not_encoded : Snapshot := matchEventsControlWrong% source_not_encoded
theorem not_encoded : checked source_not_encoded = some false := by
  apply via proposal_not_encoded
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceWrong% source_not_encoded

private def source_late_get := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();replies=[null];reads=[,];expect=[0];var out=RegExp.prototype[Symbol.match].call(rx,subj);assert.sameValue(out,null);assert.sameValue(events,'FSECG');
"#
private def proposal_late_get : Snapshot := matchEventsControlWrong% source_late_get
theorem late_get : checked source_late_get = some false := by
  apply via proposal_late_get
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact matchEventsEvidenceWrong% source_late_get

#print axioms JsProof.Test262.RegExpMatchEvents.Wrong.log_order
#print axioms JsProof.Test262.RegExpMatchEvents.Wrong.not_encoded
#print axioms JsProof.Test262.RegExpMatchEvents.Wrong.late_get

end JsProof.Test262.RegExpMatchEvents.Wrong
