import Test262KeyedValidCompact

/-!
Synthetic grammar, lexical safety and mutation checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Compact
set_option Elab.async false
set_option maxHeartbeats 2500000

#print axioms JsProof.Test262.KeyedValid.Compact.map_atoms
#print axioms JsProof.Test262.KeyedValid.Compact.set_atoms
#print axioms JsProof.Test262.KeyedValid.Compact.map_grammar
#print axioms JsProof.Test262.KeyedValid.Compact.set_grammar
#print axioms JsProof.Test262.KeyedValid.Compact.names
#print axioms JsProof.Test262.KeyedValid.Compact.recognized_gap
#print axioms JsProof.Test262.KeyedValid.Compact.recognized_declaration
#print axioms JsProof.Test262.KeyedValid.Compact.verified
#print axioms JsProof.Test262.KeyedValid.Compact.passBoth

def m : Pattern := ⟨"cache","sample",true,true,true⟩
def s : Pattern := ⟨"bucket","v",false,true,false⟩

theorem sample_map : m.text = "{\n  const cache = new Map([[sample, sample]]);\n  assert.sameValue(cache.size, 1);\n  assert.sameValue(cache.has(sample), true);\n  assert.sameValue(cache.get(sample), sample);\n  cache.delete(sample);\n  assert.sameValue(cache.size, 0);\n  assert.sameValue(cache.has(sample), false);\n  cache.set(sample, sample);\n  assert.sameValue(cache.size, 1);\n  assert.sameValue(cache.has(sample), true);\n  assert.sameValue(cache.get(sample), sample);\n};\n\n" := by kernel_rfl
theorem sample_set : s.text = "{\n  const bucket = new Set([v, v]);\n  assert.sameValue(bucket.size, 1);\n  assert.sameValue(bucket.has(v), true);\n  bucket.delete(v);\n  assert.sameValue(bucket.size, 0);\n  bucket.add(v);\n  assert.sameValue(bucket.has(v), true);\n  assert.sameValue(bucket.size, 1);\n};\n" := by kernel_rfl

theorem parser_agrees_map : Segments.decode m.text = some m.item := by kernel_rfl
theorem parser_agrees_set : Segments.decode s.text = some s.item := by kernel_rfl

theorem wrong_owner : (Pattern.mk "Map" "value" true true true).safe = false := by kernel_rfl
theorem inner_shadow : (Pattern.mk "cache" "cache" true true true).safe = false := by kernel_rfl
theorem unsafe_key : (Pattern.mk "cache" "x /*" true false false).safe = false := by kernel_rfl
theorem absent_key : Segments.check [] false [m.item] = false := by kernel_rfl
theorem changed_query : decide (m.text = "{\n  const cache = new Map([[sample, sample]]);\n  assert.sameValue(cache.size, 1);\n  assert.sameValue(cache.has(sample), true);\n  assert.sameValue(cache.get(sample), sample);\n  cache.delete(sample);\n  assert.sameValue(cache.size, 0);\n  assert.sameValue(cache.has(sample), true);\n  cache.set(sample, sample);\n  assert.sameValue(cache.size, 1);\n  assert.sameValue(cache.has(sample), true);\n  assert.sameValue(cache.get(sample), sample);\n};\n\n") = false := by kernel_rfl
theorem wrong_pair : decide (s.text = "{\n  const bucket = new Set([v, w]);\n  assert.sameValue(bucket.size, 1);\n  assert.sameValue(bucket.has(v), true);\n  bucket.delete(v);\n  assert.sameValue(bucket.size, 0);\n  bucket.add(v);\n  assert.sameValue(bucket.has(v), true);\n  assert.sameValue(bucket.size, 1);\n};\n") = false := by kernel_rfl

end Compact
end JsProof.Test262.KeyedValid
