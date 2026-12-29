import Test262BufferConversionsRuns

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
abbrev Lines := List String

def quote (s : String) := "\"" ++ s ++ "\""

def sign (neg : Bool) := if neg then "-" else ""

def atom : Atom → String
  | .decimal neg n digit =>
    sign neg ++ n.repr ++ (match digit with | none => "" | some d => "." ++ d.repr)
  | .infinity neg => sign neg ++ "Infinity"
  | .nan => "NaN"
  | .flag b => if b then "true" else "false"
  | .nil => "null"
  | .text s => quote s

def heading (f : Family) (h : Heading) :=
  let integral := if f = .slice then "non-negative integral numbers" else "integral numbers"
  "  // " ++ match h with
    | .direct => "Unmodified " ++ integral
    | .fractions => "Truncated " ++ integral
    | .negatives => "Negative integral numbers"
    | .coerced => "Coerced to integral numbers"
    | .nan => "Coerced to NaN and mapped to 0"
    | .clamped => "Clamped"

def entry (f : Family) (e : Entry) (last : Bool) : Lines :=
  let intro := match e.heading with
    | none => []
    | some label => [heading f label]
  let comma := if last then "" else ","
  let note := if e.powerNote then " // Math.pow(2, 53) = 9007199254740992" else ""
  intro ++ ["  [" ++ atom e.row.raw ++ ", " ++ e.row.expected.repr ++ "]" ++ comma ++ note]

def table (f : Family) : List Entry → Lines
  | [] => ["];",""]
  | e::es => entry f e es.isEmpty ++ table f es

def intro (f : Family) : Lines :=
  let (method,arg) := if f = .slice then ("sliceToImmutable","undefined, undefined")
    else ("transferToImmutable","undefined")
  let msg := if f = .slice then "(" ++ arg ++ ")" else arg
  ["","","var ab = new ArrayBuffer(8);",
   "assert.sameValue(ab." ++ method ++ "().byteLength, 8,",
   "  \"Must default to receiver byteLength.\");",
   "ab = new ArrayBuffer(8);",
   "assert.sameValue(ab." ++ method ++ "(" ++ arg ++ ").byteLength, 8,",
   "  \"Must default " ++ msg ++ " to receiver byteLength.\");",""] ++
  match f with
  | .transfer => ["var goodLengths = ["]
  | .slice => ["function make32ByteArrayBuffer() {",
              "  var ab = new ArrayBuffer(32);",
              "  var view = new Uint8Array(ab);",
              "  for (var i = 0; i < 8; i++) view[i] = i + 1;",
              "  return ab;",
              "}",
              "",
              "var goodInputs = ["]

def indent (lines : Lines) : Lines :=
  lines.map (fun s => if s = "" then "" else "  " ++ s)

def whitespace := "var whitespace = \"\\t\\v\\f\\uFEFF\\u3000\\n\\r\\u2028\\u2029\";"

def invalid : Lines := ["  // non-numbers",
  "  typeof Symbol === undefined ? undefined : [Symbol(\"1\"), TypeError],",
  "  typeof Symbol === undefined || !Symbol.for ? undefined : [Symbol.for(\"1\"), TypeError],",
  "  typeof BigInt === undefined ? undefined : [BigInt(1), TypeError],"]

def symbolGuard := "if (typeof Symbol === undefined || !Symbol.toPrimitive) continue;"

def title : Form → String
  | .value => "valueOf"
  | .fallback => "toString"
  | .exotic => "[Symbol.toPrimitive]"
  | .direct => ""

def logItem : Side × Method → String
  | (side,method) =>
    let lhs := match side with
      | .start => "start"
      | .stop => "end"
      | .good => "good"
      | .bad | .length => ""
    match method with
    | .exotic => if lhs = "" then "Symbol.toPrimitive(number)"
      else lhs ++ "[Symbol.toPrimitive](number)"
    | .valueOf | .toString =>
      (if lhs = "" then "" else lhs ++ ".") ++
        (if method = .valueOf then "valueOf" else "toString")

def record (t : Trace) :=
  "[" ++ String.intercalate ", " (t.map (fun item => quote (logItem item))) ++ "]"

def exhausted (f : Family) : Lines :=
  let (name,method,newBuffer) := if f = .slice then
    ("objBad","sliceToImmutable","make32ByteArrayBuffer()")
    else ("objLength","transferToImmutable","new ArrayBuffer(8)")
  let test (how : Form) :=
    let operation := if how = .fallback then "Ordinary" else "Exotic"
    let label := method ++ "(bad" ++ operation ++ "ToPrimitive)"
    ["ab = " ++ newBuffer ++ ";",
     "assert.throws(TypeError, function() {",
     "  ab." ++ method ++ "(" ++ name ++ ");",
     "}, " ++ quote label ++ ");",
     "assert.compareArray(calls, " ++ record (how.after .length []) ++ ",",
     "  " ++ quote (label ++ " calls") ++ ");"]
  ["","var calls = [];","var " ++ name ++ " = {"] ++
  ["  toString() {",
  "    calls.push(\"toString\");",
  "    return {};",
  "  },",
  "  valueOf() {",
  "    calls.push(\"valueOf\");",
  "    return {};",
  "  }",
  "};"] ++ test .fallback ++
  ["if (typeof Symbol !== undefined && Symbol.toPrimitive) {",
   "  calls = [];","  " ++ name ++ "[Symbol.toPrimitive] = function(hint) {"] ++
  ["    calls.push(\"Symbol.toPrimitive(\" + hint + \")\");",
  "    return {};",
  "  };"] ++ indent (test .exotic) ++ ["}",""]

end Emit

end JsProof.Test262.BufferConversions
