import Test262EvalArgumentsEnter

/-!
A full outer reader for direct eval calls. It keeps the actual string values and distinguishes empty spread on each side, the dense pair iterator, and a spread-only call. The inner parser runs after argument collection on the first actual argument only. No ellipsis with separated dots and no line break after return are allowed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

abbrev Tokens := RelationOrder.Tokens
inductive Inputs where
  | leading (src : Text)
  | trailing (src : Text)
  | pair (x y : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | abrupt
  | empty
  | first (x y : Text) (want : Nat)
  | exhausted (count : Nat)
  | scope (args : Inputs) (outer inner : Text) (want : Nat) (after : Text) (count : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,_,'!'::'='::'='::cs => do pure (.notEqual::(← scan n false cs))
  | n+1,ln,'.'::'.'::'.'::cs => do pure (.standard ⟨.word "...",ln⟩::(← scan n false cs))
  | n+1,ln,'<'::cs => do pure (.standard ⟨.word "<",ln⟩::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,t) ← Runtime.Lex.read false line c cs
    let rest ← scan n part.after t
    match part with
    | .space _ => pure rest
    | .symbol k => pure (.standard ⟨k,line⟩::rest)

def lex (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) true (bytes s) with
  | none => reject "unsupported-token" "eval arguments"
  | some ts => .ok ts

namespace Read

open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)
open CallOrder.Read (number)

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def stop := take [.rp,.semi]
def argument := take [.word "eval",.lp]
def spread := take [.word "...",.word "iter"]

def immediate (ts : Tokens) : Option Program := do
  match ts with
  | .standard ⟨.word "assert",_⟩::.standard ⟨.dot,_⟩::.standard ⟨.word "throws",_⟩::t =>
    let t ← take [.lp,.word "ReferenceError",.comma,.word "function",.lp,.rp,.lc] t
    let t ← take [.word "unresolvable",.rp,.semi,.rc] (← argument t)
    guard (← stop t).isEmpty
    pure .abrupt
  | .standard ⟨.word "assert",_⟩::_ =>
    let t ← take [.rp,.comma,.word "undefined"] (← argument (← same ts))
    guard (← stop t).isEmpty
    pure .empty
  | _ =>
    let (x,t) ← string (← argument (← take [.word "var",.word "x",.semi] ts))
    let (y,t) ← string (← take [.comma] t)
    let t ← take [.word "if",.lp,.word "x"] (← stop t)
    let (n,t) ← number (← notEqual t)
    let t ← CallOrder.Read.diagnostic (take [.word "x"]) (← take [.rp,.lc] t)
    guard t.isEmpty
    pure (.first x y n)

def elements : Tokens → Option (Option (Text × Text) × Tokens)
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "elements",_⟩::t => do
    let (x,t) ← string (← take [.eq,.lb] t)
    let (y,t) ← string (← take [.comma] t)
    pure (some (x,y),← take [.comma,.rb,.semi] t)
  | ts => some (none,ts)

def block (ts : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "i",.word "<",.word "elements",.dot,.word "length",.rp,.lc] ts
  let t ← take [.word "return"] t
  noLine t
  let t ← take [.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon] t
  take [.word "elements",.lb,.word "i",.rb,.rc,.semi,.rc] t

def iterator (full : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "nextCount",.eq,.number 0,.semi] ts
  let t ← take [.word "var",.word "iter",.eq,.lc,.rc,.semi,.word "iter",.lb] t
  let t ← take [.word "Symbol",.dot,.word "iterator",.rb,.eq] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
  noLine t
  let t ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc] t
  let t ← take [.word "var",.word "i",.eq,.word "nextCount"] t
  noLine t
  let t ← take [.increment,.semi] t
  let t ← if full then block t else pure t
  let t ← take [.word "return"] t
  noLine t
  let t ← take [.lc,.word "done",.colon,.word "true",.comma,.word "value",.colon] t
  take [.word "undefined",.rc,.semi,.rc,.rc,.semi,.rc,.semi] t

def inputs (values : Option (Text × Text)) (ts : Tokens) : Option (Inputs × Tokens) := do
  let t ← argument ts
  match values with
  | some (x,y) => pure (.pair x y,← stop (← spread t))
  | none =>
    match t with
    | .standard ⟨.str x,_⟩::t =>
      pure (.trailing x,← stop (← spread (← take [.comma] t)))
    | _ =>
      let (x,t) ← string (← take [.comma] (← spread t))
      pure (.leading x,← stop t)

def count (ts : Tokens) : Option Nat := do
  let (n,t) ← number (← take [.word "nextCount",.comma] (← same ts))
  guard (← stop t).isEmpty
  pure n

def localCall (ts : Tokens) : Option Program := do
  let (values,t) ← elements ts
  let t ← iterator values.isSome t
  match t with
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "result",_⟩::t =>
    guard values.isNone
    let t ← stop (← spread (← argument (← take [.eq] t)))
    let t ← stop (← take [.word "result",.comma,.word "undefined"] (← same t))
    pure (.exhausted (← count t))
  | _ =>
    let (outer,t) ← string (← take [.word "var",.word "x",.eq] t)
    let t ← take [.semi,.lp,.word "function",.lp,.rp,.lc,.word "var",.word "x",.eq] t
    let (inner,t) ← string t
    let (args,t) ← inputs values (← take [.semi] t)
    let (n,t) ← number (← take [.word "x",.comma] (← same t))
    let t ← take [.rc,.rp,.lp,.rp,.semi] (← stop t)
    let (after,t) ← string (← take [.word "x",.comma] (← same t))
    pure (.scope args outer inner n after (← count (← stop t)))

end Read

def parse (ts : Tokens) : Option Program := Read.immediate ts <|> Read.localCall ts

end JsProof.Test262.EvalArguments
