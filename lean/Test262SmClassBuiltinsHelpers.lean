import Test262SmClassBuiltinsSyntax
import Test262SmGeneratorSyntaxChunks
import Test262AsyncFromSyncSyntax

/-!
Validate two helper bodies with rest parameters, the instanceof and Array comparisons, the exact derived constructor and the two sibling prototype updates. The loop retains the expected variable of each actual method call independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken numberToken)
open GeneratorMeta (ascii)
open TypedArrays (Element)

def dots := Lexeme.word "#..."
def less := Lexeme.word "#<"
def regex := Lexeme.word "#/Regexp Argument/"

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/','R'::'e'::'g'::'e'::'x'::'p'::' '::'A'::'r'::'g'::'u'::'m'::'e'::'n'::'t'::'/'::xs =>
      some (.symbol regex,xs)
  | '\n',_ => some (.space true,cs)
  | ' ',_ => some (.space line,cs)
  | '.','.'::'.'::more => some (.symbol dots,more)
  | '<','!'::_ | '<','<'::_ | '<','='::_ => none
  | '<',_ => some (.symbol less,cs)
  | _,_ => Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def check (query : List Lexeme) (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.comma] (← take query (← same t)))
  pure (b,← take [.rp,.semi] t)

def inspectClass (x : String) := check [.word "instance",.word "instanceof",.word x]

def argsHeader (name : String) :=
  take [.word "function",.word name,.lp,.word "builtin",.comma,dots,.word "args",.rp,.lc]

def assertHelpers (t : Tokens) : Option (Expectations × Tokens) := do
  let t ← take [.word "function",.word "testBuiltinInstanceIsInstanceOf",.lp,.word "instance",
    .comma,.word "builtin",.comma,.word "class_",.rp,.lc] t
  let (sub,t) ← inspectClass "class_" t
  let (base,t) ← inspectClass "builtin" t
  let (isArray,t) ← check [.word "Array",.dot,.word "isArray",.lp,.word "instance",.rp]
    (← take [.word "if",.lp,.word "builtin",.same,.word "Array",.rp] t)
  let t ← argsHeader "testBuiltinInstance" (← take [.rc] t)
  let t ← take [.word "class",.word "sub",.word "extends",.word "builtin",.lc,
    .word "constructor",.lp,dots,.word "args",.rp,.lc,.word "super",.lp,dots,.word "args",
    .rp,.semi,.word "this",.dot,.word "called",.eq,.word "true",.semi,.rc,.rc,
    .word "let",.word "instance",.eq,.word "new",.word "sub",.lp,dots,.word "args",.rp,.semi] t
  let (called,t) ← check [.word "instance",.dot,.word "called"] t
  let t ← take [.word "testBuiltinInstanceIsInstanceOf",.lp,.word "instance",.comma,
    .word "builtin",.comma,.word "sub",.rp,.semi,.rc] t
  pure (⟨sub,base,isArray,called⟩,t)

def inherited (x : String) := take [.word "class",.word x,.word "extends",.word "builtin",.lc,.rc,.semi]
def marker (x value : String) := take [.word "const",.word x,.eq,.str (ascii value),.semi]
def write (cls x : String) := take [.word cls,.dot,.word "prototype",.dot,.word "prop",
  .eq,.word x,.semi]
def instantiate (x cls : String) := take [.word "let",.word x,.eq,.word "new",.word cls,
  .lp,dots,.word "args",.rp,.semi]
def read (x : String) (t : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word name,_⟩::t ← take [.word "f",.lp,.word x,.comma] t | none
  guard (name = "prop1" ∨ name = "prop2")
  pure (decide (name = "prop1"),← take [.rp,.semi] t)

def pair (t : Tokens) : Option (Pair × Tokens) := do
  let t ← argsHeader "testBuiltinMultipleSubclasses" t
  let t ← take [.word "function",.word "f",.lp,.word "obj",.comma,.word "prop",.rp,.lc] t
  let t ← take [.word "obj",.dot,.word "prop",.comma,.word "prop",.rp,.semi,.rc] (← same t)
  let t ← inherited "sub2" (← inherited "sub1" t)
  let t ← marker "prop2" "B" (← marker "prop1" "A" t)
  let t ← write "sub2" "prop2" (← write "sub1" "prop1" t)
  let t ← instantiate "instance2" "sub2" (← instantiate "instance1" "sub1" t)
  let t ← take [.word "testBuiltinInstanceIsInstanceOf",.lp,.word "instance1",.comma,
    .word "builtin",.comma,.word "sub1",.rp,.semi] t
  let (n,t) ← numberToken (← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",less] t)
  guard (0 < n)
  let t ← take [.increment,.rp,.lc] (← tight (← take [.semi,.word "i"] t))
  let (x,t) ← read "instance1" t
  let (y,t) ← read "instance2" t
  pure (⟨n,x,y⟩,← take [.rc,.rc] t)

def spreadTo (name : String) := take [.word name,.lp,.word "builtin",.comma,dots,.word "args",.rp,.semi]
def helpers (t : Tokens) : Option (Expectations × Pair × Tokens) := do
  let (test,t) ← assertHelpers t
  let (properties,t) ← pair t
  let t ← argsHeader "testBuiltin" t
  let t ← spreadTo "testBuiltinMultipleSubclasses" (← spreadTo "testBuiltinInstance" t)
  pure (test,properties,← take [.rc] t)

end JsProof.Test262.SmClassBuiltins
