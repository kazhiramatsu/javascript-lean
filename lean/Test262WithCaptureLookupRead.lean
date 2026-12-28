import Test262WithCaptureProgram
import Test262ForInGuardLex

/-!
Recover the exact location of the x binding from the function declarations, argument lists and lookup body. Require the return expression to be on the same logical line as return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open GeneratorMeta (key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def literal (ts : Tokens) : Option (V × Tokens) := do
  let (d,t) ← ParameterScope.Read.literal ts
  pure (.primitive d,t)

def assertion (lhs : List Lexeme) (message : Option String) : Reader V := fun ts => do
  let (v,t) ← literal (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma]) ts)
  let more := match message with
    | none => []
    | some message => [Lexeme.comma,.str (ascii message)]
  pure (v,← take (more ++ [.rp,.semi]) t)

def bind (x : String) : Reader V := fun ts => do
  let (v,t) ← literal (← take [.word "var",.word x,.eq] ts)
  pure (v,← take [.semi] t)

def getClosure (x : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.word x,.semi,.rc] (← tight t)

def brace := take [.word "with",.lp,.word "o",.rp,.lc]

def getter (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.word "return"] (← brace ts))
  let t ← take [.word "x",.semi,.rc,.rc,.word "return"] t
  take [.word "innerf",.lp,.word "o"] (← tight t)

def returnCall (ts : Tokens) : Option Tokens := take [.rp,.semi,.rc] ts

def readArgument (whereFrom : Placement) (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "f",.lp,.word "o",.rp,.lc] ts
  let (outer,t) ← if whereFrom = .outer then do
      let (v,t) ← bind "x" t
      pure (some v,t)
    else some (none,t)
  let t ← take [.word "function",.word "innerf",.lp,.word "o"] t
  let t ← if whereFrom = .parameter then take [.comma,.word "x"] t else some t
  let t ← take [.rp,.lc] t
  let (loaded,t) ← if whereFrom = .localVar then do
      let (v,t) ← bind "x" t
      pure (some v,t)
    else some (outer,t)
  let t ← getter t
  let (init,t) ← if whereFrom = .parameter then do
      let (v,t) ← literal (← take [.comma] t)
      pure (some v,t)
    else some (loaded,t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "f",.lp,.lc]
    (← returnCall t)
  let (v,t) ← match init with
    | some value => some (value,t)
    | none => do literal (← take [.word "x",.colon] t)
  let (expected,t) ← literal (← take [.rc,.rp,.comma] t)
  let [] ← take [.rp,.semi] t | none
  pure ⟨.argument whereFrom v,[expected]⟩

def deletion (ts : Tokens) : Option Program := do
  let (v,t) ← literal (← take [.word "var",.word "obj",.eq,.lc,.word "test262id",.colon] ts)
  let t ← take [.rc,.semi,.word "with",.lp,.word "obj",.rp,.lc,.word "var",
    .word "test262id",.eq,.word "delete",.word "obj",.dot,.word "test262id",.semi,.rc] t
  let (a,t) ← assertion [.word "obj",.dot,.word "test262id"] none t
  let (b,[]) ← assertion [.word "test262id"] none t | none
  pure ⟨.deletion v,[a,b]⟩

end JsProof.Test262.WithCapture
