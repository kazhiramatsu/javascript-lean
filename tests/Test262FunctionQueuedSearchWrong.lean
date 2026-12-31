import Test262FunctionQueuedSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionQueuedSearch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionQueuedSearch.lexAll s | none
  let c ← FunctionQueuedSearch.parse ts
  return FunctionQueuedSearch.check c

theorem stale : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(1);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('abc');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'abc');assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem wrong_tail : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(0);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('four');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'our');assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem wrong_status : checked r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect='other';
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(1);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('x');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionQueuedSearch.Wrong.stale
#print axioms JsProof.Test262.FunctionQueuedSearch.Wrong.wrong_tail
#print axioms JsProof.Test262.FunctionQueuedSearch.Wrong.wrong_status

end JsProof.Test262.FunctionQueuedSearch.Wrong
