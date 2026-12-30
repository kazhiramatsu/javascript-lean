import Test262RegExpSearchTrace
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpSearchTrace.Ordinary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Option Program

elab "queryControlOrdinary%" src:ident : term => do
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

private def source_sequence := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(7)];seen=[-3,,];want=[0,-3];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,7);assert.sameValue(events,'GS'+'EC'+'GS'+'<index>');clear();answers=[null];seen=[4];want=[0,4];out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,-1);assert.sameValue(events,'GSECGS');"#
private def proposal_sequence : Snapshot := queryControlOrdinary% source_sequence
theorem sequence : checked source_sequence = some true := by
  apply via proposal_sequence
  all_goals kernel_rfl

private def source_positive_zero := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[box(-1)];seen=[0,0];want=[];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,-1);assert.sameValue(events,'GECG<index>');"#
private def proposal_positive_zero : Snapshot := queryControlOrdinary% source_positive_zero
theorem positive_zero : checked source_positive_zero = some true := by
  apply via proposal_positive_zero
  all_goals kernel_rfl

private def source_negative_zero := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[null];seen=[-0,0];want=[0,-0];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,-1);assert.sameValue(events,'GSECGS');"#
private def proposal_negative_zero : Snapshot := queryControlOrdinary% source_negative_zero
theorem negative_zero : checked source_negative_zero = some true := by
  apply via proposal_negative_zero
  all_goals kernel_rfl

private def source_skip_restore := r#"var k;var events;var subj;var answers;var seen;var want;function box(index){return new Proxy({index},{get(o,key){events+='<'+key+'>';return o[key];}});}var rx={get lastIndex(){events+='G';return seen[k];},set lastIndex(x){events+='S';assert.sameValue(x,want[k]);},get exec(){events+='E';return function(y){events+='C';assert.sameValue(y,subj);return answers[k++];};},};function clear(){k=0;events='';subj='utf';}clear();answers=[null];seen=[9,9];want=[0];var out=RegExp.prototype[Symbol.search].call(rx,subj);assert.sameValue(out,-1);assert.sameValue(events,'GSECG');"#
private def proposal_skip_restore : Snapshot := queryControlOrdinary% source_skip_restore
theorem skip_restore : checked source_skip_restore = some true := by
  apply via proposal_skip_restore
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpSearchTrace.Ordinary.sequence
#print axioms JsProof.Test262.RegExpSearchTrace.Ordinary.positive_zero
#print axioms JsProof.Test262.RegExpSearchTrace.Ordinary.negative_zero
#print axioms JsProof.Test262.RegExpSearchTrace.Ordinary.skip_restore

end JsProof.Test262.RegExpSearchTrace.Ordinary
