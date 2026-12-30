import Test262RegExpReplaceTraceRun
import Test262RegExpSplitTraceHeader

/-! Getter declarations expose separate global and unicode reads. Neither
may be substituted for reading flags on this ordinary receiver. The
result trap counts key "0" reads independently on every proxy. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace
open RegExpSplitTrace (declaration logged same observer trapHead trapTail indexPair execGetter)

def proxyClauses :=
  ["function P(A, index, matched2) {","var i = 0;","A.index = index;"] ++
  trapHead ++ ["if (matched2 !== undefined && name == 0) {","if (i == 1) {",
      "return matched2;","}","i++;","}"] ++ trapTail

def loggedGetter (name : String) :=
  ["get " ++ name ++ "() {","log += \"get:" ++ name ++ ",\"","},"]

def readFlags : List String :=
  ["get flags() {",logged "get" "flags","var flags = \"\";",
   "if (global) flags += \"g\";","if (unicode) flags += \"u\";","return flags;","},"] ++
    loggedGetter "global" ++ loggedGetter "unicode"

def headerLines : List String :=
  ["n","log","target","global","unicode","execResult","lastIndexResult",
   "lastIndexExpected"].map declaration ++ observer ++ proxyClauses ++
   ["var myRegExp = {"] ++ readFlags ++ indexPair ++ execGetter ++
   ["};","function reset() {","n = 0;","log = \"\";"]

def definition := "function replaceFunc(...args) {"
def operation := "ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "

end JsProof.Test262.RegExpReplaceTrace
