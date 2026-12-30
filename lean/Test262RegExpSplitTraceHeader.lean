import Test262RegExpSplitTraceRun

/-! Closed productions for the property monitor, result forwarding trap,
species factory, and cursor closures. Log labels and inline assertions
are syntax, not a trace extracted from the expected observations. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpSplitTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

def left (s : List Char) := s.dropWhile (fun c => c == ' ' || c == '\t')

def declaration (name : String) := "var " ++ name ++ ";"

def logged (op : String) (name : String) :=
  "log += \"" ++ op ++ ":" ++ name ++ ",\";"

def same (a b : String) := "assert.sameValue(" ++ a ++ ", " ++ b ++ ");"

def observer : List String :=
  let loop := "for (var i = 0; i < 10; i++)"
  ["var arraySetterObserved = false;",
   "function startObserve() {",loop ++ " {",
   "Object.defineProperty(Array.prototype, i, {",
   "set: function(v) {","arraySetterObserved = true;","},",
   "configurable: true,","});","}","}",
   "function stopObserve() {",loop,"delete Array.prototype[i]","}",
   "startObserve();"]

def trapHead : List String :=
  ["return new Proxy(A, {","get(that, name) {","log += \"get:result[\" + name + \"],\";"]

def trapTail : List String := ["return that[name];","}","});","}"]

def reader (field source : String) :=
  ["get " ++ field ++ "() {",logged "get" field,"return " ++ source ++ ";","},"]

def indexPair :=
  reader "lastIndex" "lastIndexResult[n]" ++
    ["set lastIndex(v) {",logged "set" "lastIndex",same "v" "lastIndexExpected[n]","},"]

def execGetter : List String :=
  ["get exec() {",logged "get" "exec","return function(S) {",logged "call" "exec",
   same "S" "target","return execResult[n++];","};","},"]

def splitterEntries := indexPair ++ reader "flags" "flags" ++ execGetter

def constructorEntry : List String :=
  ["get constructor() {",logged "get" "constructor","return {",
   "get [Symbol.species]() {",logged "get" "species",
   "return function(pattern, flags) {",same "pattern" "myRegExp",same "flags" "expectedFlags",
   logged "call" "constructor","return {"] ++ splitterEntries ++ ["};","};","}","};","},"]

def headerLines : List String :=
  ["n","log","target","flags","expectedFlags","execResult",
   "lastIndexResult","lastIndexExpected"].map declaration ++ observer ++ ["function P(A) {"] ++
  trapHead ++ trapTail ++ ["var myRegExp = {"] ++ constructorEntry ++ reader "flags" "flags" ++
  ["};","function reset() {","n = 0;","log = \"\";"]

def resetTail := ["arraySetterObserved = false;","}"]

def operation := "ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"

def spelling (line : String) (s : List Char) : Bool := bytes line == s

end JsProof.Test262.RegExpSplitTrace
