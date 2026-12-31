import Test262SmTypedSealRun

/-!
Each allocation starts a new local block. Parse every tested result, numeric length and caller-visible assertion. The second var declaration reuses array. No unparsed suffix or mutation is allowed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

open GeneratorMeta (ascii)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Program where
  blocks : List Block
  deriving Lean.ToExpr

def allocation (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "new",.word "Int32Array",.lp] ts)
  pure (n,← take [.rp] t)

def reset (declare : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← if declare then take [.word "var"] ts else some ts
  let (n,t) ← allocation (← take [.word "array",.eq] t)
  pure (n,← take [.semi] t)

def check (l : Option Level) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word (match l with
      | none => "isExtensible" | some .sealed => "isSealed" | some .frozen => "isFrozen"),.lp]

def expect (l : Option Level) (ts : Tokens) : Option (Command × Tokens) := do
  let (b,t) ← booleanToken (← take [.rp,.comma] ts)
  pure (.ask l b,← take [.rp,.semi] t)

def direct (l : Level) (ts : Tokens) : Option (Block × Tokens) := do
  let (n,t) ← allocation (← check (some l) ts)
  let (c,t) ← expect (some l) t
  pure (⟨n,[c]⟩,t)

def ask (l : Option Level) (ts : Tokens) : Option (Command × Tokens) := do
  expect l (← take [.word "array"] (← check l ts))

def insert := take [.word "array",.dot,.word "b",.eq,.str (ascii "test"),.semi]
def prevent := take [.word "Object",.dot,.word "preventExtensions",.lp,.word "array",.rp,.semi]

def define (l : Level) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "array",.comma,
    .str (ascii "b"),.comma,.lc,.word "configurable",.colon,.word "false"] ts
  let t ← match l with
    | .sealed => some t
    | .frozen => take [.comma,.word "writable",.colon,.word "false"] t
  take [.rc,.rp,.semi] t

def refuse (l : Level) (ts : Tokens) : Option Tokens := do
  let name := match l with | .sealed => "seal" | .frozen => "freeze"
  take [.word "Object",.dot,.word name,.lp,.word "array",.rp,.rp,.semi] (← throws "TypeError" ts)

def cluster (l : Level) (ts : Tokens) : Option (List Block × Tokens) := do
  let (a,t) ← direct l ts
  let (b,t) ← direct l t
  let (n,t) ← reset true t
  let (c,t) ← ask (some l) (← prevent t)
  let (m,t) ← reset false t
  let t ← insert t
  let (before,t) ← match l with
    | .sealed => some ([],t)
    | .frozen => do
      let (q,t) ← ask (some l) t
      pure ([q],t)
  let (d,t) ← ask (some l) (← prevent t)
  let (e,t) ← ask (some l) (← define l t)
  let (k,t) ← reset false t
  let (last,t) ← match l with
    | .sealed => do
      let (f,t) ← ask (some l) (← refuse l (← insert t))
      let t ← take [.word "array",.dot,.word "c",.eq,.number 15,.rp,.semi]
        (← throws "TypeError" t)
      pure ([.add,.refuse l,f,.newKey],t)
    | .frozen => do
      let (f,t) ← ask none (← refuse l t)
      let (g,t) ← ask (some l) t
      pure ([.refuse l,f,g],t)
  pure ([a,b,⟨n,[.prevent,c]⟩,⟨m,[.add] ++ before ++ [.prevent,d,.define l,e]⟩,⟨k,last⟩],t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← cluster .sealed ts
  let (b,[]) ← cluster .frozen t | none
  pure ⟨a ++ b⟩

end JsProof.Test262.SmTypedSeal
