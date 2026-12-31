import Test262FunctionQueuedSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionQueuedSearch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionQueuedSearch.lexAll s | none
  let c ← FunctionQueuedSearch.parse ts
  return FunctionQueuedSearch.check c

theorem moved : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem out_of_range : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(6);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('hi');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'');assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem passive : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o)}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(8);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('test');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionQueuedSearch.Ordinary.moved
#print axioms JsProof.Test262.FunctionQueuedSearch.Ordinary.out_of_range
#print axioms JsProof.Test262.FunctionQueuedSearch.Ordinary.passive

end JsProof.Test262.FunctionQueuedSearch.Ordinary
