import Test262RegExpEscapeLoop
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEscapeLoop.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_var : accepted "const x=\"AZ\";x.split(\"\").forEach(c => {assert.sameValue(RegExp.escape(`.${d}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_extra : accepted "const x=\"AZ\";x.split(\"\").forEach(c => {assert.sameValue(RegExp.escape(`.${c}${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_effect : accepted "const x=\"AZ\";x.split(\"\").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${go()}`);});" = false := by kernel_rfl

theorem excluded_separator : accepted "const x=\"AZ\";x.split(\"A\").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_alias : accepted "const x=\"AZ\";x.split(\"\").forEach(x => {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_line : accepted "const x=\"AZ\";x.split(\"\").forEach(c\n=> {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_skip : accepted "const x=\"AZ\";x.split(\"\").some(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_shadow : accepted "const RegExp=\"AZ\";x.split(\"\").forEach(c => {assert.sameValue(RegExp.escape(`.${c}`),`\\\\.${c}`,`part ${c}`);});" = false := by kernel_rfl

theorem excluded_index : accepted "const x=\"!\";for(const c of x){const want=`\\\\x${c.codePointAt(1).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_radix : accepted "const x=\"!\";for(const c of x){const want=`\\\\x${c.codePointAt(0).toString(10)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_mutable : accepted "const x=\"!\";for(const c of x){let want=`\\\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "const x=\"!\";for(const c of x){const c=`\\\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),want,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_receiver : accepted "const x=\"!\";for(const c of x){const want=`\\\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(x),want,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_cross : accepted "const x=\"!\";for(const c of x){const want=`\\\\x${c.codePointAt(0).toString(16)}`;assert.sameValue(RegExp.escape(c),x,`case ${c}`);}" = false := by kernel_rfl

theorem excluded_plain : accepted "const mark='\\u2003'; assert.sameValue(RegExp.escape(mark),'\\\\u2003',`${x()}\\\\u2003`);" = false := by kernel_rfl

theorem excluded_trailing : accepted "const x=\"b\";assert.sameValue(RegExp.escape(`.${x}`),`\\\\.${x}`,`part ${x}`);other();" = false := by kernel_rfl

end JsProof.Test262.RegExpEscapeLoop.Boundary

#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_wrong_var
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_effect
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_separator
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_skip
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_radix
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_mutable
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_cross
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_plain
#print axioms JsProof.Test262.RegExpEscapeLoop.Boundary.excluded_trailing
