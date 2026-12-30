import Test262RegExpStickyTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStickyTable.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpStickyTable.lexAll s | none
  let c ← RegExpStickyTable.parse ts
  return RegExpStickyTable.check c

theorem two_calls : checked r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);sweep(/\b/y,"A",[{lastIndex:0,matches:[""],index:0},{lastIndex:1,matches:[""],index:1}]);"# = some true := by kernel_rfl
theorem lazy_match : checked r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/.*?(a)/y,"aa",[{lastIndex:1,matches:["a","a"],index:0},{lastIndex:2,matches:["a","a"],index:1},null]);"# = some true := by kernel_rfl
theorem multiline : checked r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/^x/my,"\nx",[null,{lastIndex:2,matches:["x"],index:1},null]);"# = some true := by kernel_rfl
theorem backtrack : checked r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/.*(a)/y,"aa",[{lastIndex:2,matches:["aa","a"],index:0},{lastIndex:2,matches:["a","a"],index:1},null]);"# = some true := by kernel_rfl
theorem at_end : checked r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/\B/y,"",[{lastIndex:0,matches:[""],index:0}]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpStickyTable.Ordinary.two_calls
#print axioms JsProof.Test262.RegExpStickyTable.Ordinary.lazy_match
#print axioms JsProof.Test262.RegExpStickyTable.Ordinary.multiline
#print axioms JsProof.Test262.RegExpStickyTable.Ordinary.backtrack
#print axioms JsProof.Test262.RegExpStickyTable.Ordinary.at_end

end JsProof.Test262.RegExpStickyTable.Ordinary
