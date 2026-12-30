import Test262RegExpMatchEvents
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpMatchEvents.Boundary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Option Lex.Tokens

elab "matchEventsControlBoundary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let ts := match lexAll s with | .ok ts => some ts | .error _ => none
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpSymbolSplitScan.first a,RegExpSymbolSplitScan.second a b,ts))

private theorem via {s : String} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpSymbolSplitScan.first x.1 = x.2.2.1)
    (tail : RegExpSymbolSplitScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : (match RegExpSymbolSplitScan.combine x.2.2.1 x.2.2.2.1 with
        | .ok ts => some ts | .error _ => none) = x.2.2.2.2)
    (body : x.2.2.2.2.bind parse = none) : checked s = none := by
  rw [checked]
  unfold lexAll RegExpSymbolSplitScan.lexAll
  rw [chunks]
  dsimp only
  rw [RegExpSymbolSplitScan.lexCut,ite_eq_left bind,start,tail]
  rw [← joined] at body
  cases choice : RegExpSymbolSplitScan.combine x.2.2.1 x.2.2.2.1 with
  | error => rfl
  | ok ts =>
    rw [choice] at body
    change parse ts = none at body
    dsimp only
    rw [body]
    rfl

private def source_excluded_getter_label := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get names(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_getter_label : Snapshot := matchEventsControlBoundary% source_excluded_getter_label
theorem excluded_getter_label : checked source_excluded_getter_label = none := by
  apply via proposal_excluded_getter_label
  all_goals kernel_rfl

private def source_excluded_mode_shadow := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var mode="";if(mode)mode+="g";if(uni)mode+="u";return mode;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_mode_shadow : Snapshot := matchEventsControlBoundary% source_excluded_mode_shadow
theorem excluded_mode_shadow : checked source_excluded_mode_shadow = none := by
  apply via proposal_excluded_mode_shadow
  all_goals kernel_rfl

private def source_excluded_duplicate_prototype := r#"var idx;var events;var subj;var uni;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_duplicate_prototype : Snapshot := matchEventsControlBoundary% source_excluded_duplicate_prototype
theorem excluded_duplicate_prototype : checked source_excluded_duplicate_prototype = none := by
  apply via proposal_excluded_duplicate_prototype
  all_goals kernel_rfl

private def source_excluded_wrong_key := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.matchAll].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_wrong_key : Snapshot := matchEventsControlBoundary% source_excluded_wrong_key
theorem excluded_wrong_key : checked source_excluded_wrong_key = none := by
  apply via proposal_excluded_wrong_key
  all_goals kernel_rfl

private def source_excluded_trap_shadow := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,enabled){if(enabled) events+="<"+enabled+">";return o[enabled];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_trap_shadow : Snapshot := matchEventsControlBoundary% source_excluded_trap_shadow
theorem excluded_trap_shadow : checked source_excluded_trap_shadow = none := by
  apply via proposal_excluded_trap_shadow
  all_goals kernel_rfl

private def source_excluded_array_miss := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make([])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_array_miss : Snapshot := matchEventsControlBoundary% source_excluded_array_miss
theorem excluded_array_miss : checked source_excluded_array_miss = none := by
  apply via proposal_excluded_array_miss
  all_goals kernel_rfl

private def source_excluded_hole := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[,];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_hole : Snapshot := matchEventsControlBoundary% source_excluded_hole
theorem excluded_hole : checked source_excluded_hole = none := by
  apply via proposal_excluded_hole
  all_goals kernel_rfl

private def source_excluded_restricted := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return
replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_restricted : Snapshot := matchEventsControlBoundary% source_excluded_restricted
theorem excluded_restricted : checked source_excluded_restricted = none := by
  apply via proposal_excluded_restricted
  all_goals kernel_rfl

private def source_excluded_counter_split := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx + +];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_counter_split : Snapshot := matchEventsControlBoundary% source_excluded_counter_split
theorem excluded_counter_split : checked source_excluded_counter_split = none := by
  apply via proposal_excluded_counter_split
  all_goals kernel_rfl

private def source_excluded_wrong_json := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(replies),`["v"]`);assert.sameValue(events,'FEC');
"#
private def proposal_excluded_wrong_json : Snapshot := matchEventsControlBoundary% source_excluded_wrong_json
theorem excluded_wrong_json : checked source_excluded_wrong_json = none := by
  apply via proposal_excluded_wrong_json
  all_goals kernel_rfl

private def source_excluded_more := r#"var idx;var events;var subj;var mode;var uni;var enabled;var replies;var reads;var expect;
function make(a){return new Proxy(a,{get(o,k){if(enabled) events+="<"+k+">";return o[k];}});}
var rx={get flags(){events+="F";var opts="";if(mode)opts+="g";if(uni)opts+="u";return opts;},
 get global(){events+="!"}, get unicode(){events+="?"},
 get lastIndex(){events+="G";return reads[idx];},set lastIndex(x){events+="S";assert.sameValue(x,expect[idx]);},
 get exec(){events+="E";return function(y){events+="C";assert.sameValue(y,subj);return replies[idx++];};},};
function clear(){idx=0;events="";subj="xyz";mode=true;uni=false;enabled=true;}
clear();mode=false;replies=[make(["v"])];reads=[];expect=[];var out=RegExp.prototype[Symbol.match].call(rx,subj);enabled=false;assert.sameValue(JSON.stringify(out),`["v"]`);assert.sameValue(events,'FEC');
idx=8;"#
private def proposal_excluded_more : Snapshot := matchEventsControlBoundary% source_excluded_more
theorem excluded_more : checked source_excluded_more = none := by
  apply via proposal_excluded_more
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_getter_label
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_mode_shadow
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_duplicate_prototype
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_trap_shadow
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_array_miss
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_counter_split
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_wrong_json
#print axioms JsProof.Test262.RegExpMatchEvents.Boundary.excluded_more

end JsProof.Test262.RegExpMatchEvents.Boundary
