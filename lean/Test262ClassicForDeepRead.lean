import Test262ClassicForDeepProgram
import Test262ClassicForLabelRead

/-!
Both modes require the same probes on the hoisted names.
Only sloppy code can omit declarations for identifiers assigned
without var. All nine upper bounds, postfix restrictions and the
entire string accumulator expression are read from the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken)
open ForInGuard (ne testError)
open ClassicForLabel (lex)
open GeneratorMeta (ascii)

def ix (i : Nat) := Lexeme.word ("index" ++ toString i)
def allIndices := List.range 9
def deepest := Lexeme.word "__in__deepest__loop"

def prelude (l : Layout) : List Lexeme :=
  match l.mode with
  | .sloppy => []
  | .both =>
    [.word "var",.word "__str"] ++
      allIndices.flatMap (fun i => if inlineVar l i then [] else [.comma,ix i]) ++ [.semi]

def probe (key : Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "try",.lc,key,.eq,key,.semi,.rc,
    .word "catch",.lp,.word "e",.rp,.lc] ts
  take [.rc] (← testError [] ts)

def probes : List Nat → Tokens → Option Tokens
  | [],ts => some ts
  | i::is,ts => do probes is (← probe (ix i) ts)

def boundToken : Bound → Lexeme
  | .root n => .number n
  | .ancestor k => ix k

def heads (l : Layout) : List Bound → Nat → Tokens → Option Tokens
  | [],_,ts => some ts
  | b::bs,d,ts => do
    let ts ← take [.word "for",.lp] ts
    let ts ← if inlineVar l d then take [.word "var"] ts else some ts
    let ts ← take [ix d,.eq,.number 0,.semi,ix d,.word "<=",boundToken b,.semi,ix d] ts
    let ts ← take [.increment,.rp,.lc] (← tight ts)
    heads l bs (d+1) ts

def appendRow : List Lexeme :=
  [.word "var",deepest,.semi,.word "__str",.addEq,.str []] ++
  allIndices.flatMap (fun i => [.plus,ix i]) ++ [.plus,.str [10],.semi] ++
  List.replicate 9 .rc

def finish (ts : Tokens) : Option Values.Text := do
  let ts ← take appendRow ts
  let (wanted,ts) ← textToken (← take [.word "if",.lp,.word "__str",ne] ts)
  let ts ← testError [.plus,.word "__str"] (← take [.rp,.lc] ts)
  let [] ← take [.rc] ts | none
  pure wanted

def scriptBody (l : Layout) (ts : Tokens) : Option (Bool × Values.Text) := do
  let ts ← probe deepest (← take (prelude l) ts)
  let ts ← probes (if l.mixed then headSites else []) ts
  let ts ← take [.word "__str",.eq,.str [],.semi] ts
  match heads l (shape true) 0 ts with
  | some tail => pure (true,← finish tail)
  | none => pure (false,← finish (← heads l (shape false) 0 ts))

def choose (mode : Mode) (ts : Tokens) : Option (Bool × Bool × Values.Text) := do
  match scriptBody ⟨mode,true⟩ ts with
  | some pair => pure (true,pair)
  | none => pure (false,← scriptBody ⟨mode,false⟩ ts)

def read (mode : Mode) (ts : Tokens) : Option Program := do
  let (mixed,wide,expected) ← choose mode ts
  pure ⟨⟨mode,mixed⟩,wide,expected⟩

theorem read_mode {m ts p} (parsed : read m ts = some p) : p.layout.mode = m := by
  rw [read] at parsed
  cases h : choose m ts with
  | none => rw [h] at parsed; cases parsed
  | some result =>
    obtain ⟨_,_,_⟩ := result
    rw [h] at parsed
    cases parsed
    rfl

end JsProof.Test262.ClassicForDeep
