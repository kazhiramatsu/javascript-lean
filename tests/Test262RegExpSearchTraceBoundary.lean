import Test262RegExpSearchTrace
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpSearchTrace.Boundary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Option Lex.Tokens

elab "queryControlBoundary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let ts := match lexAll s with | .ok ts => some ts | .error _ => none
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts))

private theorem via {s : String} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpArrowScan.first x.1 = x.2.2.1)
    (tail : RegExpArrowScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : (match RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 with
        | .ok ts => some ts | .error _ => none) = x.2.2.2.2)
    (body : x.2.2.2.2.bind parse = none) : checked s = none := by
  rw [checked]
  unfold lexAll RegExpArrowScan.lexAll
  rw [chunks]
  dsimp only
  rw [RegExpArrowScan.lexCut,ite_eq_left bind,start,tail]
  rw [← joined] at body
  cases choice : RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 with
  | error => rfl
  | ok ts =>
    rw [choice] at body
    change parse ts = none at body
    dsimp only
    rw [body]
    rfl

private def source_excluded_shadow := r#"var k;var events;var subj;var answers;var seen;var want;function box(events){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_shadow : Snapshot := queryControlBoundary% source_excluded_shadow
theorem excluded_shadow : checked source_excluded_shadow = none := by
  apply via proposal_excluded_shadow
  all_goals kernel_rfl

private def source_excluded_shadow_log := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,events){events+='<'+events+'>';return o[events];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_shadow_log : Snapshot := queryControlBoundary% source_excluded_shadow_log
theorem excluded_shadow_log : checked source_excluded_shadow_log = none := by
  apply via proposal_excluded_shadow_log
  all_goals kernel_rfl

private def source_excluded_shadow_arg := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(subj){events+='C';assert.sameValue(subj,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_shadow_arg : Snapshot := queryControlBoundary% source_excluded_shadow_arg
theorem excluded_shadow_arg : checked source_excluded_shadow_arg = none := by
  apply via proposal_excluded_shadow_arg
  all_goals kernel_rfl

private def source_excluded_repeat_name := r#"var k;var events;var seen;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_repeat_name : Snapshot := queryControlBoundary% source_excluded_repeat_name
theorem excluded_repeat_name : checked source_excluded_repeat_name = none := by
  apply via proposal_excluded_repeat_name
  all_goals kernel_rfl

private def source_excluded_syntax_error := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k + +];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_syntax_error : Snapshot := queryControlBoundary% source_excluded_syntax_error
theorem excluded_syntax_error : checked source_excluded_syntax_error = none := by
  apply via proposal_excluded_syntax_error
  all_goals kernel_rfl

private def source_excluded_restricted := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return
answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_restricted : Snapshot := queryControlBoundary% source_excluded_restricted
theorem excluded_restricted : checked source_excluded_restricted = none := by
  apply via proposal_excluded_restricted
  all_goals kernel_rfl

private def source_excluded_wrong_symbol := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.replace].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_wrong_symbol : Snapshot := queryControlBoundary% source_excluded_wrong_symbol
theorem excluded_wrong_symbol : checked source_excluded_wrong_symbol = none := by
  apply via proposal_excluded_wrong_symbol
  all_goals kernel_rfl

private def source_excluded_wrong_slot := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({answer},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_excluded_wrong_slot : Snapshot := queryControlBoundary% source_excluded_wrong_slot
theorem excluded_wrong_slot : checked source_excluded_wrong_slot = none := by
  apply via proposal_excluded_wrong_slot
  all_goals kernel_rfl

private def source_excluded_more := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');subj='extra';"#
private def proposal_excluded_more : Snapshot := queryControlBoundary% source_excluded_more
theorem excluded_more : checked source_excluded_more = none := by
  apply via proposal_excluded_more
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_shadow_log
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_shadow_arg
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_repeat_name
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_syntax_error
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.RegExpSearchTrace.Boundary.excluded_more

end JsProof.Test262.RegExpSearchTrace.Boundary
