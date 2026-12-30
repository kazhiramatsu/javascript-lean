import Test262StringReplaceMatrix
import Test262Reflexivity

/-! Synthetic kernel controls for individual grammar productions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StringReplaceMatrix.Boundary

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

theorem excluded_late : assertions [
    r#"assert.throws(TypeError, () => "".replaceAll(RegExp("ω"), ""));"#] = none := by kernel_rfl

theorem excluded_wrong_type : assertions [
    r#"assert.throws(Error, () => String.prototype.replaceAll.call(null));"#] = none := by kernel_rfl

theorem excluded_called : assertions [
    r#"assert.throws(TypeError, () => {"#,
    r#"  "".replaceAll({[Symbol.match]: neverCalled(), flags: "xy"}, "");"#,
    r#"});"#] = none := by kernel_rfl

theorem excluded_sticky : assertions [
    r#"assert.sameValue("zyz".replace(/z/y, "W"), "WyW");"#] = none := by kernel_rfl

theorem excluded_foreign : assertions [
    r#"assert.sameValue("δςδ".replace(g.RegExp("δ", "u"), ""), "ς");"#] = none := by kernel_rfl

theorem excluded_hook : assertions [
    r#"assert.sameValue("X".replace({"#,
    r#"  [Symbol.match]: true,"#,
    r#"  [Symbol.match]: () => "!","#,
    r#"  flags: "zzz","#,
    r#"}, "00"), "!");"#] = none := by kernel_rfl

theorem excluded_invoke : assertions [
    r#"assert.sameValue("y*y".replaceAll("y", () => ({valueOf(){ return 2; }})), "[object Object]*[object Object]");"#] = none := by kernel_rfl

theorem excluded_strict : functions [
    r#"  "$&": function(searchString, position, string) {"#,
    r#"    "use sloppy";"#,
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
    r#"  },"#] = none := by kernel_rfl

theorem excluded_same_receiver : functions [
    r#"  "$&": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, null);"#,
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
    r#"  },"#] = none := by kernel_rfl

theorem excluded_return_line : functions [
    r#"  "$&": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    return"#,
    r#"string.substring(position, position + searchString.length);"#,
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
    r#"  },"#] = none := by kernel_rfl

theorem excluded_alias : functions [
    r#"  "$&": function(searchString, searchString, string) {"#,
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
    r#"  },"#] = none := by kernel_rfl

theorem excluded_arity : functions [
    r#"  "$&": function(searchString, position, string, extra) {"#,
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
    r#"  },"#] = none := by kernel_rfl

theorem excluded_skips : loops [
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
    r#"    }"#,
    r#"  }"#,
    r#"}"#] = none := by kernel_rfl

theorem excluded_wrong_pattern : loops [
    r#"{"#,
    r#"  const strings = ["P", "ω"];"#,
    r#"  const pattern = "";"#,
    r#"  const re = /(?:)/gu;"#,
    r#"  for (let [replacementString, replacementFunction] of Object.entries(replacer)) {"#,
    r#"    for (let string of strings) {"#,
    r#"      let a = string.replaceAll(pattern, replacementString);"#,
    r#"      let b = string.replaceAll(pattern, replacementFunction);"#,
    r#"      let expected = string.replace(re, replacementString);"#,
    r#"      assert.sameValue(a, expected);"#,
    r#"      assert.sameValue(b, expected);"#,
    r#"    }"#,
    r#"  }"#,
    r#"}"#] = none := by kernel_rfl

theorem excluded_callback : loops [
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
    r#"      let b = string.replaceAll(pattern, replacementString);"#,
    r#"      let expected = string.replace(re, replacementString);"#,
    r#"      assert.sameValue(a, expected);"#,
    r#"      assert.sameValue(b, expected);"#,
    r#"    }"#,
    r#"  }"#,
    r#"  }"#,
    r#"}"#] = none := by kernel_rfl

theorem excluded_capture : loops [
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
    r#"    let re = RegExp(other, "g");"#,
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
    r#"}"#] = none := by kernel_rfl

theorem excluded_sparse : loops [
    r#"{"#,
    r#"  const tests = ["#,
    r#"    {"#,
    r#"      strings: ["#,
    r#"        "m",, "z","#,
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
    r#"}"#] = none := by kernel_rfl

theorem excluded_tail : checked [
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
    r#"}"#,
    r#"foo();"#] = none := by kernel_rfl

theorem excluded_shadow : checked [
    r#"function neverCalled() {"#,
    r#"  assert.sameValue(true, false, "unexpected call");"#,
    r#"}"#,
    r#"let Object; const g = $262.createRealm().global;"#,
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
    r#"}"#] = none := by kernel_rfl

theorem excluded_embedded : checked [
    r#"function neverCalled() {"#,
    r#"  assert.sameValue(true, false, "unexpected call");"#,
    r#"}"#,
    r#"const g = $262.createRealm().global;"#,
    r#"assert.sameValue("z".replace(/x/g, "y"), "z");"#,
    r#"const replacer = {"#,
    r#"  "X": function(searchString, position, string) {"#,
    r#"    "use strict";"#,
    r#"    assert.sameValue(this, undefined);"#,
    r#"    return /*"#,
    r#"*/ "X";"#,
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
    r#"}"#] = none := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_late
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_wrong_type
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_called
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_sticky
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_foreign
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_hook
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_invoke
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_strict
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_same_receiver
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_return_line
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_alias
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_arity
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_skips
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_wrong_pattern
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_callback
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_capture
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_sparse
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_tail
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringReplaceMatrix.Boundary.excluded_embedded

end JsProof.Test262.StringReplaceMatrix.Boundary
