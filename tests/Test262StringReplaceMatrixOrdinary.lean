import Test262StringReplaceMatrix
import Test262Reflexivity

/-! Synthetic kernel controls for individual grammar productions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StringReplaceMatrix.Ordinary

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

theorem metadata : assertions [
    r#"assert.sameValue(String.prototype.replaceAll.length, 2);"#,
    r#"assert.sameValue(String.prototype.replaceAll.name, "replaceAll");"#,
    r#"assert.sameValue(typeof String.prototype.replaceAll, "function");"#] = some true := by kernel_rfl

theorem rejections : assertions [
    r#"assert.throws(TypeError, () => "".replaceAll(g.RegExp("ω"), ""));"#,
    r#"assert.throws(TypeError, () => "".replaceAll(/z/, ""));"#,
    r#"assert.throws(TypeError, () => String.prototype.replaceAll.call(null));"#,
    r#"assert.throws(TypeError, () => String.prototype.replaceAll.call(undefined));"#,
    r#"assert.throws(TypeError, () => {"#,
    r#"  "".replaceAll({[Symbol.match]: neverCalled, flags: "xy"}, "");"#,
    r#"});"#,
    r#"assert.throws(TypeError, () => {"#,
    r#"  "".replaceAll({[Symbol.match]: neverCalled, flags: null}, "");"#,
    r#"});"#,
    r#"assert.throws(TypeError, () => {"#,
    r#"  "".replaceAll({[Symbol.match]: neverCalled, flags: undefined}, "");"#,
    r#"});"#] = some true := by kernel_rfl

theorem local_foreign : assertions [
    r#"assert.sameValue("zyz".replace(/z/g, "W"), "WyW");"#,
    r#"assert.sameValue("δςδ".replace(g.RegExp("δ", "g"), ""), "ς");"#] = some true := by kernel_rfl

theorem override : assertions [
    r#"assert.sameValue("X".replace({"#,
    r#"  [Symbol.match]: true,"#,
    r#"  [Symbol.replace]: () => "!","#,
    r#"  flags: "zzz","#,
    r#"}, "00"), "!");"#] = some true := by kernel_rfl

theorem converted : assertions [
    r#"assert.sameValue("y*y".replaceAll("y", () => ({valueOf(){ return 1; }})), "[object Object]*[object Object]");"#,
    r#"assert.sameValue("1 1".replaceAll("1", () => ({toString(){ return 1; }})), "1 1");"#] = some true := by kernel_rfl

theorem slices : functions [
    r#"  "$&": function(searchString, position, string) {"#,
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
    r#"  },"#] = some true := by kernel_rfl

theorem miss : loops [
    r#"{"#,
    r#"  const tests = ["#,
    r#"    { string: "x", pattern: "Y" },"#,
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
    r#"}"#] = some true := by kernel_rfl

theorem repeated : loops [
    r#"{"#,
    r#"  const tests = ["#,
    r#"    {"#,
    r#"      strings: ["#,
    r#"        "m", "z","#,
    r#"      ],"#,
    r#"      pattern: "m","#,
    r#"    },"#,
    r#"    {"#,
    r#"      strings: ["#,
    r#"        "ω", "ψψ","#,
    r#"      ],"#,
    r#"      pattern: "ψ","#,
    r#"    },"#,
    r#"  ];"#,
    r#"  for (let {strings, pattern} of tests) {"#,
    r#"    let re = RegExp(pattern, "g");"#,
    r#"  for (let [replacementString, replacementFunction] of Object.entries(replacer)) {"#,
    r#"    for (let string of strings) {"#,
    r#"      let a = string.replaceAll(pattern, replacementString);"#,
    r#"      let b = string.replaceAll(pattern, replacementFunction);"#,
    r#"      let expected = string.replace(re, replacementString);"#,
    r#"      assert.sameValue(a, expected);"#,
    r#"      assert.sameValue(b, expected);"#,
    r#"    }"#,
    r#"  }"#,
    r#"  }"#,
    r#"}"#] = some true := by kernel_rfl

theorem full : checked [
    r#"function neverCalled() {"#,
    r#"  assert.sameValue(true, false, "unexpected call");"#,
    r#"}"#,
    r#"const g = $262.createRealm().global;"#,
    r#"assert.sameValue("z".replace(/x/g, "y"), "z");"#,
    r#"const replacer = {"#,
    r#"  "X": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    return "X";"#,
    r#"  },"#,
    r#"};"#,
    r#"{"#,
    r#"  const strings = ["v", "λ"];"#,
    r#"  const pattern = "";"#,
    r#"  const re = /(?:)/g;"#,
    r#"  for (let [replacementString, replacementFunction] of Object.entries(replacer)) {"#,
    r#"    for (let string of strings) {"#,
    r#"      let a = string.replaceAll(pattern, replacementString);"#,
    r#"      let b = string.replaceAll(pattern, replacementFunction);"#,
    r#"      let expected = string.replace(re, replacementString);"#,
    r#"      assert.sameValue(a, expected);"#,
    r#"      assert.sameValue(b, expected);"#,
    r#"    }"#,
    r#"  }"#,
    r#"}"#] = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.metadata
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.rejections
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.local_foreign
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.override
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.converted
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.slices
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.miss
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.repeated
#print axioms JsProof.Test262.StringReplaceMatrix.Ordinary.full

end JsProof.Test262.StringReplaceMatrix.Ordinary
