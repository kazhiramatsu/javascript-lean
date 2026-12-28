import Test262ClassicForCellsHistory
import Test262ForOfScopeObserve

/-!
The position of the short-circuit operand and the order of declarations are preserved. All function expressions have a single return of the captured variable. The allowed SameValue arguments are literal primitives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCells
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open ForOf (semi)
open ForOf.Lexical (Answer assignAtom atom before capture closure sameValue)

def lex := AsyncFromSync.lexAll

def call (name : String) := sameValue [.word ("probe" ++ name),.lp,.rp]

def boundary (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "probeFirst",.semi,.word "var",.word "probeSecond",
    .eq,.word "null",.semi,.word "for",.lp,.word "let",.word "x",.eq] ts
  let (a,ts) ← atom ts
  let (b,ts) ← atom (← take [.semi,.word "probeSecond",.same,.word "null",.semi,
    .word "x",.eq] ts)
  let ts ← take [.rp,.word "if",.lp,.bang,.word "probeFirst",.rp] ts
  let ts ← take [.semi,.word "else"] (← capture "probeFirst" ts)
  let ts ← semi (← capture "probeSecond" ts)
  let (x,ts) ← call "First" none ts
  let (y,[]) ← call "Second" none ts | none
  pure ⟨.boundary a b,[x,y]⟩

def vars (declared : List Lexeme) (ts : Tokens) : Option Tokens :=
  take ([.word "var"] ++ declared ++ [.word "probeTest",.comma,.word "probeIncr",
    .comma,.word "probeBody",.semi]) ts

def runFlag := take [.word "var",.word "run",.eq,.word "true",.semi]
def introHead := take [.word "for",.lp,.word "let",.word "x",.eq]
def startCapture := take [.comma,.word "_",.eq]

def testCapture (ts : Tokens) : Option Tokens := do
  take [.rp,.semi] (← capture "probeTest" ts)

def guarded := take [.semi,.word "run",.both,.lp]

def trailing (ts : Tokens) : Option Tokens := do
  let ts ← take [.rp] (← capture "probeIncr" ts)
  take [.comma,.word "run",.eq,.word "false",.semi] (← capture "probeBody" ts)

def testProbe := call "Test" (some "reference from \"test\" position")
def bodyProbe := call "Body" (some "reference from statement body")
def incrProbe := call "Incr" (some "reference from \"increment\" position")

def openChecks (decl : Bool) (ts : Tokens) : Option (List Answer) := do
  let (x,ts) ← call "Before" none ts
  let (start,ts) ← if decl then do
      let (d,ts) ← call "Decl" (some "reference from LexicalDeclaration") ts
      pure ([x,d],ts)
    else pure ([x],ts)
  let (y,ts) ← testProbe ts
  let (z,ts) ← bodyProbe ts
  let (w,[]) ← incrProbe ts | none
  pure (start ++ [y,z,w])

def change (ts : Tokens) : Option Program := do
  let ts ← vars [.word "probeBefore",.comma] ts
  let (x,ts) ← atom (← introHead (← runFlag ts))
  let ts ← guarded (← capture "probeBefore" (← startCapture ts))
  let (y,ts) ← atom (← take [.word "x",.eq] ts)
  let ts ← trailing (← testCapture (← take [.comma] ts))
  pure ⟨.change x y,← openChecks false ts⟩

def opening (ts : Tokens) : Option Program := do
  let (x,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← vars [.word "probeDecl",.comma] (← before ts)
  let (y,ts) ← atom (← introHead (← runFlag ts))
  let ts ← guarded (← capture "probeDecl" (← startCapture ts))
  let ts ← trailing (← testCapture ts)
  pure ⟨.opening x y,← openChecks true ts⟩

def closing (ts : Tokens) : Option Program := do
  let (x,ts) ← assignAtom [.word "let",.word "x"] ts
  let (y,ts) ← assignAtom [.word "for",.lp,.word "let",.word "x"] (← vars [] (← runFlag ts))
  let ts ← capture "probeTest" (← take [.lp] ts)
  let ts ← trailing (← take [.rp,.both,.word "run",.semi] ts)
  let (a,ts) ← bodyProbe ts
  let (b,ts) ← incrProbe ts
  let (c,ts) ← testProbe ts
  let (d,[]) ← sameValue [.word "x"] none ts | none
  pure ⟨.closing x y,[a,b,c,d]⟩

def parse (ts : Tokens) : Option Program :=
  boundary ts <|> change ts <|> opening ts <|> closing ts

end JsProof.Test262.ClassicForCells
