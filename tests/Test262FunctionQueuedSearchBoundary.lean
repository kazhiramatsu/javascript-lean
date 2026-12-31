import Test262FunctionQueuedSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionQueuedSearch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionQueuedSearch.lexAll s | return false
  return (FunctionQueuedSearch.parse ts).isSome

theorem excluded_shadow : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(next){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_guarded : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return/*
*/doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_reentry : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(query);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_array : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o,o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_member : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=n;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in [])Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_outer : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();later.onSearchResult();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_formals : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[1];(function doSearch(query){ac.startSearch(query,'',null,{query:query,onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(2);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('alpha');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(later.query,'pha');assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_stray : admitted r#"var BUGNUMBER=17;var summary='timer';var actual='ok';var expect=actual;
function Timer(){} Timer.prototype={initWithCallback:function(o){Timer.q.push(o);}};Timer.q=[];var later;
var ac={startSearch:function(q,s,n,o){later=o;}};var bm={insertBookmark:function(){},getIdForItemAt:function(){}};
function run_test(){var tagIds=[];(function doSearch(query){ac.startSearch(query,'',null,{onSearchResult:function(){var num=tagIds.length;var timer=new Timer;
var next=query.slice(8);timer.initWithCallback({notify:function(){return doSearch(next);}});}});})('test');}
run_test();later.onSearchResult();for(var i in Timer.q)Timer.q[i].notify();assert.sameValue(expect,actual,summary);run_test();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_guarded
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_reentry
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_array
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_member
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_empty
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_outer
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_formals
#print axioms JsProof.Test262.FunctionQueuedSearch.Boundary.excluded_stray

end JsProof.Test262.FunctionQueuedSearch.Boundary
