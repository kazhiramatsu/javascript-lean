import Test262RegExpSearchTrace
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpSearchTrace.Wrong

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Option Program

elab "queryControlWrong%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported tokens"
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts,parse ts))

private theorem via {s : String} {ok : Option Bool} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpArrowScan.first x.1 = x.2.2.1)
    (tail : RegExpArrowScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 = .ok x.2.2.2.2.1)
    (body : parse x.2.2.2.2.1 = x.2.2.2.2.2)
    (evaluated : x.2.2.2.2.2.map check = ok) : checked s = ok := by
  have lexed : lexAll s = .ok x.2.2.2.2.1 := by
    unfold lexAll RegExpArrowScan.lexAll
    rw [chunks]
    exact RegExpArrowScan.lex_stages bind start tail joined
  rw [checked,lexed]
  dsimp only
  rw [body]
  exact evaluated

private def source_extra_get := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[null];seen=[0,0];want=[];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,-1);assert.sameValue(events,'GECG<index>');"#
private def proposal_extra_get : Snapshot := queryControlWrong% source_extra_get
theorem extra_get : checked source_extra_get = some false := by
  apply via proposal_extra_get
  all_goals kernel_rfl

private def source_early_get := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GSEC<index>GS');"#
private def proposal_early_get : Snapshot := queryControlWrong% source_early_get
theorem early_get : checked source_early_get = some false := by
  apply via proposal_early_get
  all_goals kernel_rfl

private def source_restored_zero := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(2)];seen=[-0,0];want=[0,0];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,2);assert.sameValue(events,'GSECGS<index>');"#
private def proposal_restored_zero : Snapshot := queryControlWrong% source_restored_zero
theorem restored_zero : checked source_restored_zero = some false := by
  apply via proposal_restored_zero
  all_goals kernel_rfl

private def source_wrong_index := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,8);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');"#
private def proposal_wrong_index : Snapshot := queryControlWrong% source_wrong_index
theorem wrong_index : checked source_wrong_index = some false := by
  apply via proposal_wrong_index
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpSearchTrace.Wrong.extra_get
#print axioms JsProof.Test262.RegExpSearchTrace.Wrong.early_get
#print axioms JsProof.Test262.RegExpSearchTrace.Wrong.restored_zero
#print axioms JsProof.Test262.RegExpSearchTrace.Wrong.wrong_index

end JsProof.Test262.RegExpSearchTrace.Wrong
