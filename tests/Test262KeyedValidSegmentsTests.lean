import Test262KeyedValidSegments

/-!
Small synthetic controls for the segmented source checker.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Segments
set_option Elab.async false
set_option maxHeartbeats 2000000

#print axioms JsProof.Test262.KeyedValid.Segments.before_size
#print axioms JsProof.Test262.KeyedValid.Segments.short_trace
#print axioms JsProof.Test262.KeyedValid.Segments.same_set_prefix
#print axioms JsProof.Test262.KeyedValid.Segments.observes
#print axioms JsProof.Test262.KeyedValid.Segments.verified
#print axioms JsProof.Test262.KeyedValid.Segments.passBoth

def accepted (texts : List String) : Bool :=
  match texts.mapM decode with
  | none => false
  | some items => check [] false items

theorem test_gap : accepted ["","const seed=9;","","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}","{const table=new Map([[seed,seed]]);assert.sameValue(table.size,1);assert.sameValue(table.has(seed),true);assert.sameValue(table.get(seed),seed);table.delete(seed);assert.sameValue(table.size,0);assert.sameValue(table.has(seed),false);table.set(seed,seed);assert.sameValue(table.size,1);assert.sameValue(table.has(seed),true);assert.sameValue(table.get(seed),seed);};"] = true := by kernel_rfl

theorem test_second : accepted ["let seed;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);};","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);assert.sameValue(bag.size,1);};"] = true := by kernel_rfl

theorem test_declarationAfter : accepted ["const seed=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}","const after=10;"] = false := by kernel_rfl

theorem test_broken : accepted ["const seed=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),false);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}"] = false := by kernel_rfl

theorem test_missing : accepted ["const seed=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}"] = false := by kernel_rfl

theorem test_tail : accepted ["const seed=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);} junk"] = false := by kernel_rfl

theorem test_shadow : accepted ["let seed;","{const seed=new Set([seed,seed]);assert.sameValue(seed.size,1);assert.sameValue(seed.has(seed),true);seed.delete(seed);assert.sameValue(seed.size,0);seed.add(seed);assert.sameValue(seed.has(seed),true);assert.sameValue(seed.size,1);};"] = false := by kernel_rfl

theorem test_mapLast : accepted ["let seed;","{const table=new Map([[seed,seed]]);assert.sameValue(table.size,1);assert.sameValue(table.has(seed),true);assert.sameValue(table.get(seed),seed);table.delete(seed);assert.sameValue(table.size,0);assert.sameValue(table.has(seed),false);table.set(seed,seed);assert.sameValue(table.size,1);assert.sameValue(table.has(seed),true);};"] = false := by kernel_rfl

theorem test_unfinished : accepted ["const seed=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}/*","*/"] = false := by kernel_rfl

theorem test_repeated : accepted ["let seed;","let seed;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}"] = false := by kernel_rfl

theorem test_isolated : accepted ["const some=9;","{const bag=new Set([seed,seed]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(seed),true);bag.delete(seed);assert.sameValue(bag.size,0);bag.add(seed);assert.sameValue(bag.has(seed),true);}"] = false := by kernel_rfl

theorem test_empty : accepted ["const seed=9;"] = false := by kernel_rfl

end Segments
end JsProof.Test262.KeyedValid
