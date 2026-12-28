import Test262RegExpTextCollect
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTextCollect.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_reference : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = pieces.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_concat : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(all);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_formal : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => item[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_nonglobal : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./u).length, 6);" = false := by kernel_rfl

theorem excluded_hook : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.match].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_tdz : accepted "const all = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_repeated : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const pieces = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_arrow_line : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v\n=> v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_window : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[1]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(survey(/./gv).length, 6);" = false := by kernel_rfl

theorem excluded_wrong_name : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(assert.compareArray(survey(/\\p{Script=Han}/gu), [\"𠀀\",1]), undefined);\nconst tail = 'A\\u{20000}B\\u{10000}';\nassert.sameValue(assert.compareArray(Array.from(sample.matchAll(/\\P{ASCII}/gv), part => part[0]), [\"𠀀\",\"𐀀\"]), undefined, \"non-ASCII\");" = false := by kernel_rfl

theorem excluded_direct_alias : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(assert.compareArray(survey(/\\p{Script=Han}/gu), [\"𠀀\",1]), undefined);\nconst Array = 'A\\u{20000}B\\u{10000}';\nassert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\\P{ASCII}/gv), part => part[0]), [\"𠀀\",\"𐀀\"]), undefined, \"non-ASCII\");" = false := by kernel_rfl

theorem excluded_direct_flag : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(assert.compareArray(survey(/\\p{Script=Han}/gu), [\"𠀀\",1]), undefined);\nconst tail = 'A\\u{20000}B\\u{10000}';\nassert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\\P{ASCII}/g), part => part[0]), [\"𠀀\",\"𐀀\"]), undefined, \"non-ASCII\");" = false := by kernel_rfl

theorem excluded_free_mapper : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(assert.compareArray(survey(/\\p{Script=Han}/gu), [\"𠀀\",1]), undefined);\nconst tail = 'A\\u{20000}B\\u{10000}';\nassert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\\P{ASCII}/gv), part => sample[0]), [\"𠀀\",\"𐀀\"]), undefined, \"non-ASCII\");" = false := by kernel_rfl

theorem excluded_end : accepted "const sample = 'a𠀀b';\nfunction survey(rule) {\n  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));\n  const pieces = all.map(v => v[0]);\n  const starts = all.map(item => item.index);\n  return pieces.concat(starts);\n}\nassert.sameValue(assert.compareArray(survey(/\\p{Script=Han}/gu), [\"𠀀\",1]), undefined);\nconst tail = 'A\\u{20000}B\\u{10000}';\nassert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\\P{ASCII}/gv), part => part[0]), [\"𠀀\",\"𐀀\"]), undefined, \"non-ASCII\"); a;" = false := by kernel_rfl

end JsProof.Test262.RegExpTextCollect.Boundary

#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_concat
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_nonglobal
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_hook
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_tdz
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_window
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_direct_alias
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_direct_flag
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_free_mapper
#print axioms JsProof.Test262.RegExpTextCollect.Boundary.excluded_end
