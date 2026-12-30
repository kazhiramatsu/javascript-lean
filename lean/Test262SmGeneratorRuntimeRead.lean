import Test262SmGeneratorRuntimeSteps

/-!
Read the descriptor loop, constructor links and independent array iterator. Keep the complete declaration spelling for g, require a raw strict directive for f, disallow a line terminator before ++ or the yield operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta (V key num str flag ascii unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish textToken numberToken)
open SmGeneratorSyntax (directive rescan Recovered recovered)

def literal := "function* g() { yield 1; }"

def matchChars : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | c::cs,d::ds => if c = d then matchChars cs ds else none
  | _,_ => none

theorem matched (ok : matchChars pat raw = some tail) : raw = pat ++ tail := by
  induction pat generalizing raw with
  | nil => cases ok; rfl
  | cons c cs ih =>
    cases raw with
    | nil => cases ok
    | cons d ds =>
      rw [matchChars] at ok
      split at ok
      · next e => rw [e,ih ok]; rfl
      · cases ok

def marker := Lexeme.word "#g"

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '\n',_ => some (.space true,cs)
  | '<','='::_ | '<','!'::_ | '<','<'::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | 'f',_ =>
    match matchChars (bytes literal) ('f'::cs) with
    | some rest => some (.symbol marker,rest)
    | none => Runtime.Lex.read false line c cs
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def lex := SmScanner.lex scheme

def fnStart (name : String) := take [.word "function",.word name,.lp,.rp,.lc]
def fnEnd (name : String) (ts : Tokens) : Option Tokens := do
  finish (← take [.rc,.word name,.lp,.rp] ts)

def stmt (pat : List Lexeme) (ts : Tokens) : Option Tokens := do finish (← take pat ts)
def declare (x : String) (r : List Lexeme) := stmt ([.word "var",.word x,.eq] ++ r)

def compare (op : String) (left right : List Lexeme) :=
  stmt ([.word "assert",.dot,.word op,.lp] ++ left ++ [.comma] ++ right ++ [.rp])

def same := compare "sameValue"
def different := compare "notSameValue"
def arrays := compare "compareArray"
def varName (s : String) := [Lexeme.word s]
def member (base k : String) := [Lexeme.word base,.dot,.word k]
def objectCall (m : String) (arg : List Lexeme) :=
  [Lexeme.word "Object",.dot,.word m,.lp] ++ arg ++ [.rp]

def proto := objectCall "getPrototypeOf"
def props := objectCall "getOwnPropertyNames"
def cls := varName "GeneratorFunction"
def base := varName "GeneratorFunctionPrototype"
def commonObject := varName "GeneratorObjectPrototype"
def fnPrototype := member "Function" "prototype"

def prelude (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "assertSyntaxError",.lp,.word "str",.rp,.lc] ts
  let t ← stmt [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "Function",.lp,.word "str",.rp,.rp] t
  let t ← fnStart "f" (← take [.rc] t)
  let t ← take [.rc,marker] (← stmt [directive] t)
  let t ← declare "GeneratorFunctionPrototype" (proto (varName "g")) t
  let t ← declare "GeneratorFunction" (member "GeneratorFunctionPrototype" "constructor") t
  declare "GeneratorObjectPrototype" (member "GeneratorFunctionPrototype" "prototype") t

def sortNamed (s : String) := stmt (member s "sort" ++ [.lp,.rp])

def sameFlags (k : String) :=
  same (member "f_desc" k) (member "g_desc" k ++ [.comma,.word "prop"])

def readInstance (ts : Tokens) : Option Tokens := do
  let t ← fnStart "TestGeneratorFunctionInstance" ts
  let n := "f_own_property_names"
  let m := "g_own_property_names"
  let t ← declare n (props [.word "f"]) t
  let t ← declare m (props [.word "g"]) t
  let t ← arrays (varName n) (varName m) (← sortNamed m (← sortNamed n t))
  let t ← stmt [.word "var",.word "i"] t
  let t ← take [.word "for",.lp,.word "i",.eq,.number 0,.semi,.word "i",.word "<",
    .word n,.dot,.word "length",.semi,.word "i"] t
  let t ← take [.increment,.rp,.lc] (← tight t)
  let t ← declare "prop" [.word n,.lb,.word "i",.rb] t
  let t ← declare "f_desc" (objectCall "getOwnPropertyDescriptor" [.word "f",.comma,.word "prop"]) t
  let t ← declare "g_desc" (objectCall "getOwnPropertyDescriptor" [.word "g",.comma,.word "prop"]) t
  let t ← sameFlags "enumerable" (← sameFlags "writable" (← sameFlags "configurable" t))
  fnEnd "TestGeneratorFunctionInstance" (← take [.rc] t)

def anonymous := [Lexeme.word "function",.star,.lp,.rp,.lc,.rc]

def readPrototype (ts : Tokens) : Option Tokens := do
  let t ← fnStart "TestGeneratorFunctionPrototype" ts
  let t ← same (proto [.word "f"]) fnPrototype t
  let t ← different base fnPrototype t
  let t ← same (proto base) fnPrototype t
  let t ← same (proto anonymous) base t
  fnEnd "TestGeneratorFunctionPrototype" t

def fourNames (ts : Tokens) : Option (List Text × Tokens) := do
  let (a,t) ← textToken (← take [.word "var",.word "expected_property_names",.eq,.lb] ts)
  let (b,t) ← textToken (← take [.comma] t)
  let (c,t) ← textToken (← take [.comma] t)
  let (d,t) ← textToken (← take [.comma] t)
  pure ([a,b,c,d],← stmt [.rb] t)

def readShared (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← fnStart "TestGeneratorObjectPrototype" ts
  let t ← declare "iterProto" (proto (proto [.lb,.rb,.lb,.word "Symbol",.dot,.word "iterator",
    .rb,.lp,.rp])) t
  let t ← same (proto commonObject) [.word "iterProto"] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.lp,.word "function",.star,.lp,.rp,.lc,.word "yield"] t
  let t ← take [.number 1,.rc,.rp,.dot,.word "prototype",.rp,.comma] (← tight t)
  let t ← stmt (commonObject ++ [.rp]) t
  let (names,t) ← fourNames t
  let n := "expected_property_names"
  let m := "found_property_names"
  let t ← declare m (props commonObject) t
  let t ← arrays (varName m) (varName n) (← sortNamed m (← sortNamed n t))
  let t ← arrays (objectCall "getOwnPropertySymbols" commonObject)
    [.lb,.word "Symbol",.dot,.word "toStringTag",.rb] t
  pure (names,← fnEnd "TestGeneratorObjectPrototype" t)

end JsProof.Test262.SmGeneratorRuntime
