import Test262RuntimeLex

/-!
Read the testName helper including its default parameter, every test, both early returns and all branches. The method/type branch deliberately never compares the unused textual argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open JsProof.Test262.Runtime (Tokens Lexeme)

def wordText (s : String) := (bytes s).map Char.toNat

def property (field : String) : List Lexeme := [Lexeme.word "desc",.dot,.word field]

def test (expr value : List Lexeme) : List Lexeme :=
  List.flatten [[.word "assert",.dot,.word "sameValue",.lp],expr,[.comma],value,[.rp,.semi]]

def bool (b : Bool) : List Lexeme := [.word (if b then "true" else "false")]

def contains (x : String) (yes : Bool) : List Lexeme :=
  test [.str (wordText x),.word "in",.word "desc"] (bool yes)

def flags : List Lexeme :=
  test (property "enumerable") (bool false) ++ test (property "configurable") (bool true)

def typeName (e : List Lexeme) : List Lexeme := test (.word "typeof" :: e) [.str (wordText "function")]

def branch (cond yes no : List Lexeme) : List Lexeme :=
  List.flatten [[.word "if",.lp],cond,[.rp,.lc],yes,[.rc,.word "else",.lc],no,[.rc]]

def named (e : List Lexeme) : List Lexeme :=
  branch [.word "isFunction"] (typeName e) (test e [.word "name"])

def undefinedTest (x : String) : List Lexeme := test (property x) [.word "undefined"]

def header : List Lexeme :=
  [.word "function",.word "testName",.lp,.word "C",.comma,.word "name",.comma,
   .word "hasValue",.comma,.word "hasGetter",.comma,.word "hasSetter",.comma,
   .word "isFunction",.eq,.word "false",.rp,.lc]

def valueRead : List Lexeme :=
  named [.word "C",.dot,.word "name"]

def descriptor : List Lexeme :=
  [.word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
   .lp,.word "C",.comma,.str (wordText "name"),.rp,.semi]

def early : List Lexeme :=
  [.word "if",.lp,.bang,.word "hasValue",.both,.bang,.word "hasGetter",
   .both,.bang,.word "hasSetter",.rp,.lc]

def missing : List Lexeme :=
  test [.word "desc"] [.word "undefined"] ++ [.word "return",.semi,.rc]

def ownValue : List Lexeme :=
  [.word "if",.lp,.word "hasValue",.rp,.lc] ++ contains "value" true

def dataChecks : List Lexeme :=
  named (property "value") ++ flags ++ contains "get" false ++ contains "set" false

def accessor : List Lexeme :=
  [.word "return",.semi,.rc] ++ contains "value" false

def getChecks : List Lexeme :=
  branch [.word "hasGetter"]
    (contains "get" true ++ test (property "get" ++ [.lp,.rp]) [.word "name"] ++ flags)
    (contains "get" true ++ undefinedTest "get" ++ flags)

def setChecks : List Lexeme :=
  branch [.word "hasSetter"]
    (contains "set" true ++ typeName (property "set") ++ flags)
    (contains "set" true ++ undefinedTest "set" ++ flags) ++ [.rc]

def content : List Lexeme :=
  List.flatten [header,valueRead,descriptor,early,missing,ownValue,dataChecks,accessor,getChecks,setChecks]


end JsProof.Test262.SmClassLabels
