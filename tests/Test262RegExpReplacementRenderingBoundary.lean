import Test262RegExpReplacementRendering
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplacementRendering.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_bind_other : accepted "let calls = 0;\nlet replaceValue = /m/;\nlet oldToString = replaceValue.toString.bind(null);\nreplaceValue.toString = () => { calls += 1; return oldToString(); };\nlet newString = 'left'.replace('z', replaceValue);\nassert.sameValue(newString,'left');\nassert.sameValue(calls,1);\nassert.sameValue('abc'.replace('a', /e/), '/e/bc');" = false := by kernel_rfl

theorem excluded_line_after_return : accepted "let calls = 0;\nlet replaceValue = /m/;\nlet oldToString = replaceValue.toString.bind(replaceValue);\nreplaceValue.toString = () => { calls += 1; return\noldToString(); };\nlet newString = 'left'.replace('z', replaceValue);\nassert.sameValue(newString,'left');\nassert.sameValue(calls,1);\nassert.sameValue('abc'.replace('a', /e/), '/e/bc');" = false := by kernel_rfl

theorem excluded_wrong_receiver : accepted "let calls = 0;\nlet replaceValue = /m/;\nlet oldToString = replaceValue.toString.bind(replaceValue);\nRegExp.prototype.toString = () => { calls += 1; return oldToString(); };\nlet newString = 'left'.replace('z', replaceValue);\nassert.sameValue(newString,'left');\nassert.sameValue(calls,1);\nassert.sameValue('abc'.replace('a', /e/), '/e/bc');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Symbol = {};\nvar result;\nvar searchValue;\nsearchValue = /./iyg;\nObject.defineProperty(searchValue, Symbol.replace, {value: undefined});\nresult = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');" = false := by kernel_rfl

theorem excluded_nullish : accepted "var result;\nvar searchValue;\nsearchValue = /./iyg;\nObject.defineProperty(searchValue, Symbol.replace, {value: null});\nresult = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');" = false := by kernel_rfl

theorem excluded_method : accepted "var result;\nvar searchValue;\nsearchValue = /./iyg;\nObject.defineProperty(searchValue, Symbol.replace, {value: undefined});\nresult = 'A /./giy B /./iyg'.replace(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');" = false := by kernel_rfl

theorem excluded_hook : accepted "var result;\nvar searchValue;\nsearchValue = /./iyg;\nObject.defineProperty(searchValue, Symbol.match, {value: undefined});\nresult = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');" = false := by kernel_rfl

theorem excluded_trailer : accepted "var result;\nvar searchValue;\nsearchValue = /./iyg;\nObject.defineProperty(searchValue, Symbol.replace, {value: undefined});\nresult = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');result = null;" = false := by kernel_rfl

theorem excluded_unicode : accepted "var result;\nvar searchValue;\nsearchValue = /./iug;\nObject.defineProperty(searchValue, Symbol.replace, {value: undefined});\nresult = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');\nassert.sameValue(result, 'A x B /./iyg', 'canonical order');" = false := by kernel_rfl

end JsProof.Test262.RegExpReplacementRendering.Boundary

#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_bind_other
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_line_after_return
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_nullish
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_hook
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_trailer
#print axioms JsProof.Test262.RegExpReplacementRendering.Boundary.excluded_unicode
