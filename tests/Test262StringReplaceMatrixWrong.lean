import Test262StringReplaceMatrix
import Test262Reflexivity

/-! Synthetic kernel controls for individual grammar productions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StringReplaceMatrix.Wrong

private def linesOf : List String → Option Program
  | [] => some []
  | s::ss => do return (← line s) :: (← linesOf ss)

private def prepare (raw : List String) : Option Plan := do
  let lines ← linesOf raw
  produced lines

private def checked (raw : List String) := (prepare raw).map Plan.check

private def assertions (raw : List String) : Option Bool := do
  let lines ← linesOf raw
  let p ← actions 64 [] (List.append lines [Item.fixed "const replacer = {"])
  guard (List.isEmpty p.2)
  return p.1.all Action.check

private def functions (raw : List String) : Option Bool := do
  let lines ← linesOf raw
  let p ← rows 64 [] (List.append lines [Item.fixed "};"])
  guard (List.isEmpty p.2)
  return Objects.LiteralMatrix.registered p.1

private def loops (raw : List String) : Option Bool := do
  let lines ← linesOf raw
  let gs ← groups 64 [] lines
  return gs.all Objects.LiteralMatrix.Loop.valid

theorem arity : assertions [
    r#"assert.sameValue(String.prototype.replaceAll.length, 1);"#] = some false := by kernel_rfl

theorem metadata : assertions [
    r#"assert.sameValue(String.prototype.replaceAll.name, "replace");"#] = some false := by kernel_rfl

theorem flags : assertions [
    r#"assert.throws(TypeError, () => {"#,
    r#"  "".replaceAll({[Symbol.match]: neverCalled, flags: "g"}, "");"#,
    r#"});"#] = some false := by kernel_rfl

theorem nonliteral : assertions [
    r#"assert.sameValue("δςδ".replace(g.RegExp(".", "g"), ""), "ς");"#] = some false := by kernel_rfl

theorem missing_hit : assertions [
    r#"assert.sameValue("zyz".replace(/z/g, "W"), "Wyz");"#] = some false := by kernel_rfl

theorem override : assertions [
    r#"assert.sameValue("X".replace({"#,
    r#"  [Symbol.match]: true,"#,
    r#"  [Symbol.replace]: () => "!","#,
    r#"  flags: "zzz","#,
    r#"}, "00"), "?");"#] = some false := by kernel_rfl

theorem ignored_value : assertions [
    r#"assert.sameValue("y*y".replaceAll("y", () => ({valueOf(){ return 1; }})), "1*1");"#] = some false := by kernel_rfl

theorem one_digit : assertions [
    r#"assert.sameValue("1 1".replaceAll("1", () => ({toString(){ return 1; }})), "2 2");"#] = some false := by kernel_rfl

theorem key : functions [
    r#"  "$?": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    return string.substring(position, position + searchString.length);"#,
    r#"  },"#,
    r#"  "$&-$&": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    var s = string.substring(position, position + searchString.length);"#,
    r#"    return `${s}-${s}`;"#,
    r#"  },"#,
    r#"  "$`": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    return string.substring(0, position);"#,
    r#"  },"#,
    r#"  "$`-$`": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    var s = string.substring(0, position);"#,
    r#"    return `${s}-${s}`;"#,
    r#"  },"#] = some false := by kernel_rfl

theorem false_absence : loops [
    r#"{"#,
    r#"  const tests = ["#,
    r#"    { string: "x", pattern: "x" },"#,
    r#"  ];"#,
    r#"  for (let [replacementString, replacementFunction] of Object.entries(replacer)) {"#,
    r#"    for (let {string, pattern} of tests) {"#,
    r#"      let a = string.replaceAll(pattern, replacementString);"#,
    r#"      let b = string.replaceAll(pattern, replacementFunction);"#,
    r#"      let expected = string.replace(RegExp(pattern, "g"), replacementString);"#,
    r#"      assert.sameValue(a, expected);"#,
    r#"      assert.sameValue(b, expected);"#,
    r#"      assert.sameValue(expected, string);"#,
    r#"    }"#,
    r#"  }"#,
    r#"}"#] = some false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.arity
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.metadata
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.flags
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.nonliteral
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.missing_hit
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.override
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.ignored_value
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.one_digit
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.key
#print axioms JsProof.Test262.StringReplaceMatrix.Wrong.false_absence

end JsProof.Test262.StringReplaceMatrix.Wrong
