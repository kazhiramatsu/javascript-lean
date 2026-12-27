import Test262KeyedCombine
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.Combine.tick_iff
#print axioms JsProof.Objects.Keyed.Combine.run_sound
#print axioms JsProof.Objects.Keyed.Combine.Runs.complete
#print axioms JsProof.Objects.Keyed.Combine.Runs.unique
#print axioms JsProof.Objects.Keyed.Combine.zero_key
#print axioms JsProof.Objects.Keyed.Combine.inserted
#print axioms JsProof.Objects.Keyed.Combine.duplicate
#print axioms JsProof.Objects.Keyed.Combine.ordered
#print axioms JsProof.Objects.Keyed.Combine.seed_good
#print axioms JsProof.Objects.Keyed.Combine.result_good
#print axioms JsProof.Objects.Keyed.Combine.asked_good
#print axioms JsProof.Objects.Keyed.Combine.pulled_good
#print axioms JsProof.Objects.Keyed.Combine.step_good
#print axioms JsProof.Objects.Keyed.Combine.Runs.continue_good
#print axioms JsProof.Objects.Keyed.Combine.Runs.valid
#print axioms JsProof.Objects.Keyed.Combine.close_on_break
#print axioms JsProof.Test262.KeyedCombine.lexAll
#print axioms JsProof.Test262.KeyedCombine.parse
#print axioms JsProof.Test262.KeyedCombine.Program.both
#print axioms JsProof.Test262.KeyedCombine.Program.helpers
#print axioms JsProof.Test262.KeyedCombine.size_ok
#print axioms JsProof.Test262.KeyedCombine.resolve_iff
#print axioms JsProof.Test262.KeyedCombine.size_frame
#print axioms JsProof.Test262.KeyedCombine.constant_size
#print axioms JsProof.Test262.KeyedCombine.pure_read
#print axioms JsProof.Test262.KeyedCombine.record_same
#print axioms JsProof.Test262.KeyedCombine.native_sound
#print axioms JsProof.Test262.KeyedCombine.native_complete
#print axioms JsProof.Test262.KeyedCombine.native_iff
#print axioms JsProof.Test262.KeyedCombine.has_method
#print axioms JsProof.Test262.KeyedCombine.opened
#print axioms JsProof.Test262.KeyedCombine.pulled
#print axioms JsProof.Test262.KeyedCombine.exhausted
#print axioms JsProof.Test262.KeyedCombine.closed
#print axioms JsProof.Test262.KeyedCombine.combine_sound
#print axioms JsProof.Test262.KeyedCombine.make_fresh
#print axioms JsProof.Test262.KeyedCombine.Combined.quiet
#print axioms JsProof.Test262.KeyedCombine.Combined.valid
#print axioms JsProof.Test262.KeyedCombine.Combined.preserves
#print axioms JsProof.Test262.KeyedCombine.installed
#print axioms JsProof.Test262.KeyedCombine.derived_iff
#print axioms JsProof.Test262.KeyedCombine.changed_iff
#print axioms JsProof.Test262.KeyedCombine.patch_iff
#print axioms JsProof.Test262.KeyedCombine.restore_iff
#print axioms JsProof.Test262.KeyedCombine.eval_sound
#print axioms JsProof.Test262.KeyedCombine.membership_iff
#print axioms JsProof.Test262.KeyedCombine.identical_iff
#print axioms JsProof.Test262.KeyedCombine.spread_iff
#print axioms JsProof.Test262.KeyedCombine.reads_iff
#print axioms JsProof.Test262.KeyedCombine.compare_sound
#print axioms JsProof.Test262.KeyedCombine.step_sound
#print axioms JsProof.Test262.KeyedCombine.steps_sound
#print axioms JsProof.Test262.KeyedCombine.accept_sound
#print axioms JsProof.Test262.KeyedCombine.separate
#print axioms JsProof.Test262.KeyedCombine.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem overlap : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);" Program.helpers = true :=
  by kernel_rfl

theorem mapKeys : accepted "const a=new Set([9,4]);const b=new Map([[4,\"foo\"],[3,\"bar\"],]);const c=a.intersection(b);assert.compareArray([...c],[4]);" Program.helpers = true :=
  by kernel_rfl

theorem sameHelper : accepted "const a=new Set([9,4]);const b=new Map([[4,\"foo\"],[3,\"bar\"],]);const c=a.intersection(b);assert.compareArray([...c],[4]);" Program.both = false :=
  by kernel_rfl

theorem shorterKeyOrder : accepted "const a=new Set([4,1,7]);const b=new Set([7,4]);assert.compareArray([...a.intersection(b)],[7,4]);" Program.helpers = true :=
  by kernel_rfl

theorem wrongTieOrder : accepted "const a=new Set([4,1]);const b=new Set([1,4]);assert.compareArray([...a.intersection(b)],[1,4]);" Program.helpers = false :=
  by kernel_rfl

theorem freshIdentity : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=a.union(a);assert.sameValue(c===a,false);assert.sameValue(c instanceof Set,true);" Program.both = true :=
  by kernel_rfl

theorem notSame : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=a.union(a);assert.sameValue(c===a,true);" Program.both = false :=
  by kernel_rfl

theorem observeOriginal : accepted "const a=new Set([9,4]);const b=new Set([4,3]);assert.compareArray([...a.symmetricDifference(b)],[9,3]);assert.compareArray([...a],[9,4]);" Program.helpers = true :=
  by kernel_rfl

theorem classBuilt : accepted "class MySet extends Set{}const a=new MySet([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(c instanceof MySet,false);assert.sameValue(a instanceof MySet,true);" Program.helpers = true :=
  by kernel_rfl

theorem species : accepted "var count=0;class MySet extends Set{static get [Symbol.species](){count++;return Set;}}const a=new MySet([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(count,0);" Program.helpers = true :=
  by kernel_rfl

theorem receiverOverride : accepted "let sizeCount=0;let hasCount=0;let keysCount=0;class MySet extends Set{size(...rest){sizeCount++;return super.size(...rest);}has(...rest){hasCount++;return super.has(...rest);}keys(...rest){keysCount++;return super.keys(...rest);}}const a=new MySet([9,4]);const b=new Set([4,3]);assert.sameValue(a.isSubsetOf(b),false);assert.sameValue(keysCount,0);" Program.both = true :=
  by kernel_rfl

theorem overriddenArgument : accepted "class MySet extends Set{size(...rest){sizeCount++;return super.size(...rest);}has(...rest){hasCount++;return super.has(...rest);}keys(...rest){keysCount++;return super.keys(...rest);}}const a=new MySet([9,4]);const b=new Set([4,3]);assert.sameValue(b.isSubsetOf(a),false);" Program.both = false :=
  by kernel_rfl

theorem adder : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const originalAdd=Set.prototype.add;let count=0;Set.prototype.add=function(...rest){count++;return originalAdd.apply(this,rest);};const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(count,0);Set.prototype.add=originalAdd;" Program.helpers = true :=
  by kernel_rfl

theorem modifiedConstructor : accepted "const originalAdd=Set.prototype.add;let count=0;Set.prototype.add=function(...rest){count++;return originalAdd.apply(this,rest);};const a=new Set([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(count,0);Set.prototype.add=originalAdd;" Program.helpers = false :=
  by kernel_rfl

theorem wrongCounter : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const originalAdd=Set.prototype.add;let count=0;Set.prototype.add=function(...rest){count++;return originalAdd.apply(this,rest);};const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(count,1);Set.prototype.add=originalAdd;" Program.helpers = false :=
  by kernel_rfl

theorem postfixAsi : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const originalAdd=Set.prototype.add;let count=0;Set.prototype.add=function(...rest){count\n++;return originalAdd.apply(this,rest);};const c=a.intersection(b);assert.compareArray([...c],[4]);assert.sameValue(count,0);Set.prototype.add=originalAdd;" Program.helpers = false :=
  by kernel_rfl

theorem separateScopes : accepted "{const a=new Set([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);}{const a=new Set([9,4]);const b=new Map([[4,\"foo\"],[3,\"bar\"],]);const c=a.intersection(b);assert.compareArray([...c],[4]);}" Program.helpers = true :=
  by kernel_rfl

theorem reassignMutable : accepted "const a=new Set([9,4]);const b=new Set([4,3]);let c=a.union(b);c=a.difference(b);assert.compareArray([...c],[9]);" Program.helpers = true :=
  by kernel_rfl

theorem constantUpdate : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=a.union(b);c=a.difference(b);assert.compareArray([...c],[9]);" Program.helpers = false :=
  by kernel_rfl

theorem canon : accepted "const a=new Set([-0,NaN]);const b=new Set([+0,NaN,3]);assert.compareArray([...a.union(b)],[0,NaN,3]);" Program.helpers = true :=
  by kernel_rfl

theorem differentZero : accepted "const a=new Set([-0]);const b=new Set([]);assert.compareArray([...a.union(b)],[-0]);" Program.helpers = false :=
  by kernel_rfl

theorem subsetShortcut : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=new Set([9]);assert.sameValue(a.isSubsetOf(c),false);" Program.both = true :=
  by kernel_rfl

theorem earlyExit : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=new Set([4]);assert.sameValue(a.isDisjointFrom(c),false);" Program.both = true :=
  by kernel_rfl

theorem closeSuperset : accepted "const a=new Set([9,4]);const b=new Map([[4,\"foo\"],[3,\"bar\"],]);assert.sameValue(a.isSupersetOf(b),false);" Program.both = true :=
  by kernel_rfl

theorem noTrailing : accepted "const a=new Set([9,4]);const b=new Set([4,3]);const c=a.intersection(b);assert.compareArray([...c],[4]);0;" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.KeyedCombine
