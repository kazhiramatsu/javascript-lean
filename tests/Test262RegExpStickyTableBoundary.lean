import Test262RegExpStickyTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStickyTable.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpStickyTable.lexAll s | return false
  return (RegExpStickyTable.parse ts).isSome

theorem excluded_subject : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(p);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_changed_key : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.length,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_slot_loop : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[k]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var k=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/g,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function assert(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}assert(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k
++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[null,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"function sweep(p,s,oracle){assert.sameValue(oracle.length,s.length+1);for(var k=0;k<oracle.length;k++){var want=oracle[k];p.lastIndex=k;var got=p.exec(s);if(want===null){assert.sameValue(p.lastIndex,0);assert.sameValue(got,null);}else{assert.sameValue(p.lastIndex,want.lastIndex);assert.sameValue(got!==null,true);assert.sameValue(got.length,want.matches.length);for(var c=0;c<want.matches.length;c++)assert.sameValue(got[c],want.matches[c]);assert.sameValue(got.index,want.index);}}}sweep(/a/y,"ba",[,{lastIndex:2,matches:["a"],index:1},null,]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_changed_key
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_slot_loop
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpStickyTable.Boundary.excluded_hole

end JsProof.Test262.RegExpStickyTable.Boundary
