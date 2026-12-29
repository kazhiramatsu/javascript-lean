import Test262BufferConversionsEmit

/-!
Canonical Script productions adapted from Test262's ArrayBuffer argument-coercion and new-length-coercion cases. Copyright (C) 2025 Richard Gibson. All rights reserved. BSD license of Test262. The table entries are typed syntax. Calls, assertion operands and trace expectations are reconstructed from the form and iteration schedules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

namespace Emit

def lengthLoop (bad : Bool) (body : Lines) : Lines :=
  let name := if bad then "badLengths" else "goodLengths"
  let beginLoop := ["for (var i = 0; i < " ++ name ++ ".length; i++) {"]
  let load := if bad then ["if (!badLengths[i]) continue;",
      "var rawLength = badLengths[i][0];",
      "var expectedErr = badLengths[i][1];"] else ["var rawLength = goodLengths[i][0];",
      "var intLength = goodLengths[i][1];"]
  beginLoop ++ indent (load ++ body) ++ ["}"]

def lengthCall (bad : Bool) (param label : String) : Lines :=
  let arg := "ab.transferToImmutable(" ++ param ++ ")"
  let repr := "\"transferToImmutable(" ++ label ++ ")"
  if bad then
    ["assert.throws(expectedErr, function() {","  " ++ arg ++ ";","}, " ++ repr ++ "\");"]
  else
    ["assert.sameValue(" ++ arg ++ ".byteLength, intLength,","  " ++ repr ++ ".byteLength\");"]

def plainLength (bad space : Bool) : Lines :=
  let setup := if !space then [] else
    (if bad then ["if (typeof rawLength !== \"number\") continue;"]
    else ["if (typeof rawLength === \"number\") {",
          "  rawLength = isNegativeZero(rawLength) ? \"-0\" : String(rawLength);",
          "} else if (typeof rawLength !== \"string\") {",
          "  continue;",
          "}"]) ++
    ["var paddedLength = whitespace + rawLength + whitespace;"]
  let arg := if space then "paddedLength" else "rawLength"
  lengthLoop bad (setup ++ ["var ab = new ArrayBuffer(8);"] ++
    lengthCall bad arg ("\" + formatSimpleValue(" ++ arg ++ ") + \""))

def switchLength : Form → Lines
  | .fallback => ["badValueOf = true;","calls = [];"]
  | .exotic =>
    ["badToString = true;",symbolGuard,"calls = [];"] ++ ["objLength[Symbol.toPrimitive] = function(hint) {",
     "  calls.push(\"Symbol.toPrimitive(\" + hint + \")\");",
     "  return rawLength;",
     "};"]
  | _ => []

def boxedLength (bad : Bool) (f : Form) : Lines :=
  let label := "{ " ++ title f ++ ": () => \" + formatSimpleValue(rawLength) + \" }"
  [""] ++ switchLength f ++
    [(if f = .value then "var " else "") ++ "ab = new ArrayBuffer(8);"] ++
    lengthCall bad "objLength" label ++
    ["assert.compareArray(calls, " ++ record (f.after .length []) ++ ",",
     "  \"transferToImmutable(" ++ label ++ ") calls\");"]

def boxedLengths (bad : Bool) : Lines :=
  lengthLoop bad (["var calls = [];",
    "var badValueOf = false;",
    "var badToString = false;",
    "var objLength = {",
    "  valueOf() {",
    "    calls.push(\"valueOf\");",
    "    return badValueOf ? {} : rawLength;",
    "  },",
    "  toString() {",
    "    calls.push(\"toString\");",
    "    return badToString ? {} : rawLength;",
    "  }",
    "};"] ++ transferForms.flatMap (boxedLength bad))

def lengths (bad : Bool) : Lines :=
  plainLength bad false ++ [""] ++ (if bad then [] else [whitespace]) ++
  plainLength bad true ++ [""] ++ boxedLengths bad

def transferBody : Lines :=
  lengths false ++ ["",
  "var badLengths = [",
  "  // Out of range numbers",
  "  [-1, RangeError],",
  "  [9007199254740992, RangeError], // Math.pow(2, 53) = 9007199254740992",
  "  [Infinity, RangeError],",
  "  [-Infinity, RangeError],"] ++
  invalid ++ ["];",""] ++ lengths true ++ exhausted .transfer

end Emit

end JsProof.Test262.BufferConversions
