import Test262BufferConversionsLengths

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

def loadPair (low space : Bool) : Lines :=
  let (i,side) := if low then ("i","Start") else ("j","End")
  ["for (var " ++ i ++ " = 0; " ++ i ++ " < goodInputs.length; " ++ i ++ "++) {",
   "  var raw" ++ side ++ " = goodInputs[" ++ i ++ "][0];",
   "  var int" ++ side ++ " = goodInputs[" ++ i ++ "][1];"] ++
  if !space then [] else
    ["  var padded" ++ side ++ " = pad(raw" ++ side ++ ");",
     "  if (padded" ++ side ++ ".skip) continue;"]

def pairs (space : Bool) (body : Lines) : Lines :=
  loadPair true space ++ indent (loadPair false space ++ indent
    (["var intLength = Math.max(",
     "  0,",
     "  (intEnd >= 0 ? intEnd : 32 + intEnd) - (intStart >= 0 ? intStart : 32 + intStart)",
     ");"] ++ body) ++ ["}"]) ++ ["}"]

def referenceSetup : Lines := ["var source = make32ByteArrayBuffer();",
  "var expectContents = Array.from(new Uint8Array(source)).slice(rawStart, rawEnd);"]

def plainPairs (space : Bool) : Lines :=
  let (a,z) := if space then ("paddedStart.string","paddedEnd.string") else ("rawStart","rawEnd")
  pairs space (referenceSetup ++
    ["var dest = source.sliceToImmutable(" ++ a ++ ", " ++ z ++ ");",
     "var label = \"sliceToImmutable(\" + formatSimpleValue(" ++ a ++
       ") + \", \" + formatSimpleValue(" ++ z ++ ") + \")\";"] ++ ["assert.sameValue(dest.byteLength, intLength, label + \".byteLength\");",
    "assert.compareArray(new Uint8Array(dest), expectContents, label + \" contents\");",
    "assert.sameValue(dest.immutable, true, label + \".immutable\");"])

def ordinaryEndpoint (low : Bool) : Lines :=
  let (name,s) := if low then ("Start","start") else ("End","end")
  let hook (op label : String) :=
    ["  " ++ op ++ "() {",
     "    calls.push(" ++ quote (s ++ "." ++ op) ++ ");",
     "    return bad" ++ name ++ label ++ " ? {} : raw" ++ name ++ ";"]
  ["var bad" ++ name ++ "ValueOf = false;","var bad" ++ name ++ "ToString = false;",
   "var obj" ++ name ++ " = {"] ++ hook "valueOf" "ValueOf" ++ ["  },"] ++
    hook "toString" "ToString" ++ ["  }","};"]

def chooseEndpoints (lo hi : Form) : Lines :=
  if hi = .exotic then
    let (name,s) := if lo = .exotic then ("Start","start") else ("End","end")
    ["bad" ++ name ++ "ToString = true;"] ++
    (if lo = .exotic then [] else [symbolGuard]) ++
    ["calls = [];","obj" ++ name ++ "[Symbol.toPrimitive] = function(hint) {",
     "  calls.push(\"" ++ s ++ "[Symbol.toPrimitive](\" + hint + \")\");",
     "  return raw" ++ name ++ ";","};"]
  else
    ["bad" ++ (if hi = .value then "Start" else "End") ++ "ValueOf = true;","calls = [];"]

def boxedPair (step : Form × Form) : Lines :=
  let (lo,hi) := step
  let acquire := if lo = .value then referenceSetup
    else chooseEndpoints lo hi ++ ["source = make32ByteArrayBuffer();"]
  let label := "\"sliceToImmutable\" + reprArgs(" ++ quote (title lo) ++ ", " ++
    quote (title hi) ++ ") + "
  let test (fn args post : String) := ["assert." ++ fn ++ "(" ++ args ++ ",",
    "  " ++ label ++ quote post ++ ");"]
  let calls := record (hi.after .stop (lo.after .start []))
  let checkLog := if hi != .exotic then test "compareArray" ("calls, " ++ calls) " calls"
    else ["assert.compareArray(","  calls,","  " ++ calls ++ ","] ++
      (if lo = .exotic then ["  " ++ label ++ "\" calls\");"]
      else ["  " ++ label ++ "\" calls\"",");"])
  [""] ++ acquire ++
  [(if lo = .value then "var " else "") ++ "dest = source.sliceToImmutable(objStart, objEnd);"] ++
  test "sameValue" "dest.byteLength, intLength" ".byteLength" ++
  test "compareArray" "new Uint8Array(dest), expectContents" " contents" ++
  test "sameValue" "dest.immutable, true" ".immutable" ++ checkLog

def boxedPairs : Lines :=
  pairs false (["","var calls = [];",""] ++ ordinaryEndpoint true ++ ordinaryEndpoint false ++
    ["function reprArgs(startMethodName, endMethodName) {",
    "  var startRepr = \"{ \" + startMethodName + \": () => \" + formatSimpleValue(rawStart) + \" }\";",
    "  var endRepr = \"{ \" + endMethodName + \": () => \" + formatSimpleValue(rawEnd) + \" }\";",
    "  return \"(\" + startRepr + \", \" + endRepr + \")\";",
    "}"] ++ sliceForms.flatMap boxedPair)

def rejectPair (low : Bool) : Lines :=
  let args := if low then "rawBad, objGood" else "objGood, rawBad"
  let bad := "\" + formatSimpleValue(rawBad) + \""
  let good := "{ valueOf: () => \" + formatSimpleValue(rawGood) + \" }"
  let label := "\"sliceToImmutable(" ++ (if low then bad ++ ", " ++ good else good ++ ", " ++ bad) ++ ")"
  let log := if low then [] else Form.value.after .good []
  ["assert.throws(","  expectedErr,","  function() {","    ab.sliceToImmutable(" ++ args ++ ");",
   "  },","  " ++ label ++ "\"",");","assert.compareArray(calls, " ++ record log ++ ",",
   "  " ++ label ++ " calls\");"]

def pairFailures : Lines :=
  ["","function CustomError() {}","","var badInputs = ["] ++ invalid ++
  ["  // thrower",
  "  [",
  "    {",
  "      valueOf() {",
  "        throw new CustomError();",
  "      },",
  "      toString() {",
  "        return \"{ valueOf: throwError }\";",
  "      },",
  "    },",
  "    CustomError",
  "  ]",
  "];",
  "",
  "for (var i = 0; i < badInputs.length; i++) {",
  "  if (!badInputs[i]) continue;",
  "  var rawBad = badInputs[i][0];",
  "  var expectedErr = badInputs[i][1];",
  ""] ++ indent
    (["var ab = make32ByteArrayBuffer();",
      "var rawGood = goodInputs[i % goodInputs.length][0];",
      "var calls = [];",
      "var objGood = {",
      "  valueOf() {",
      "    calls.push(\"good.valueOf\");",
      "    return rawGood;",
      "  }",
      "};"] ++ rejectPair true ++
     ["","calls = [];"] ++ rejectPair false) ++ ["}"]

def sliceBody : Lines :=
  plainPairs false ++ ["",whitespace] ++ ["function pad(rawInput) {",
  "  if (typeof rawInput === \"string\") {",
  "    return { skip: false, string: whitespace + rawInput + whitespace };",
  "  } else if (typeof rawInput === \"number\") {",
  "    return {",
  "      skip: false,",
  "      string: whitespace + (isNegativeZero(rawInput) ? \"-0\" : rawInput) + whitespace",
  "    };",
  "  }",
  "  return { skip: true };",
  "}"] ++
  plainPairs true ++ [""] ++ boxedPairs ++ pairFailures ++ exhausted .slice

end Emit

def render (p : Program) :=
  let body := match p.family with
    | .slice => Emit.sliceBody
    | .transfer => Emit.transferBody
  String.intercalate "\n" (Emit.intro p.family ++ Emit.table p.family p.rows ++ body)

end JsProof.Test262.BufferConversions
