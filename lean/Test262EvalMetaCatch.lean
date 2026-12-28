import Test262EvalMetaReject

/-!
Catch sites and assertion helpers. Keep conditional flag writes in the parsed nested term, respect the arrow line terminator restriction and recognize ASI only at an actual boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

inductive Program where
  | rejects (a : Attempt)
  | twice (first second : Attempt)
  | construct (text : Text)
  | prototype (text : Text) (value expected : Nat)
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

namespace Read

def invoke (direct : Bool) : Reader Text := fun ts => do
  let (c,t) ← EvalScopes.Read.call ts
  guard (c.direct = direct)
  pure (c.text,← take [.semi] t)

def ordinary := take [.word "function",.word "f",.lp,.rp,.lc]
def callF := take [.word "f",.lp,.rp,.semi]
def tryStart := take [.word "try",.lc]
def catchEnd := take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "caught",.eq,
  .word "err",.semi,.rc]

def note (kind : Option String) (title : String) : List Lexeme :=
  match kind with
  | none => []
  | some s => [.comma,.str (ascii (title ++ " (" ++ s ++ " code)"))]

def assertions (kind : Option String) :=
  take ([.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "caught",.comma,
    .str (ascii "object")] ++ note kind "object value thrown" ++ [.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "caught",.dot,.word "constructor",
    .comma,.word "SyntaxError"] ++ note kind "SyntaxError thrown" ++ [.rp,.semi])

def twiceInside : Reader (SiteKind × Text)
  | ⟨.lp,_⟩ :: ⟨.word "function",_⟩ :: t => do
    let (s,t) ← invoke false (← take [.lp,.rp,.lc] t)
    pure ((.ordinary,s),← take [.rc,.rp,.lp,.rp,.semi] t)
  | ts => do
    let (s,t) ← invoke false (← take [.lp,.lc,.word "m",.lp,.rp,.lc] ts)
    pure ((.method,s),← take [.rc,.rc,.rp,.dot,.word "m",.lp,.rp,.semi] t)

def top : Reader Program := fun ts => do
  let (c,t) ← EvalScopes.Read.call (← tryStart ts)
  let t ← catchEnd (← take [.semi] t)
  let first : Attempt := ⟨.top,c.direct,c.text,.caught⟩
  if c.direct then
    pure (.rejects first,← assertions none t)
  else
    let t ← assertions (some "global") t
    let ((k,s),t) ← twiceInside (← tryStart (← take [.word "caught",.eq,.word "null",.semi] t))
    let t ← assertions (some "function") (← catchEnd t)
    pure (.twice first ⟨k,false,s,.caught⟩,t)

def arrowCall : Reader Program := fun ts => do
  let t ← AsyncFromSync.tight (← take [.word "var",.word "f",.eq,.lp,.rp] ts)
  let (s,t) ← invoke true (← take [.arrow] t)
  let t ← catchEnd (← callF (← tryStart t))
  pure (.rejects ⟨.arrow,true,s,.caught⟩,← assertions none t)

def ordinaryCall : Reader Program := fun ts => do
  let (s,t) ← invoke true (← tryStart (← ordinary ts))
  let t ← callF (← take [.rc] (← catchEnd t))
  pure (.rejects ⟨.ordinary,true,s,.caught⟩,← assertions none t)

def caught : Reader Program := fun ts => do
  let t ← take [.word "var",.word "caught",.semi] ts
  top t <|> arrowCall t <|> ordinaryCall t

def helper := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
  .word "function",.lp,.rp,.lc]

def flag (x : String) := take [.word "var",.word x,.eq,.word "false",.semi]
def unchanged (x : String) := take [.word "assert",.dot,.word "sameValue",.lp,.word x,
  .comma,.word "false"]

def executed : Reader Program := fun ts => do
  let (s,t) ← invoke true (← ordinary (← flag "executed" ts))
  guard (inner s = some (.superCall .before))
  let t ← callF (← helper (← take [.rc] t))
  let t ← unchanged "executed" (← take [.rc,.rp,.semi] t)
  pure (.rejects ⟨.ordinary,true,s,.check⟩,← take [.rp,.semi] t)

def evaluatedArg : Reader Program := fun ts => do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "method",.lp,.rp,.lc]
    (← flag "evaluatedArg" ts)
  let (s,t) ← invoke true t
  guard (inner s = some (.superCall .argument))
  let t ← helper (← AsyncFromSync.finish (← take [.rc,.rc] t))
  let t ← unchanged "evaluatedArg" (← take [.word "obj",.dot,.word "method",.lp,.rp,.semi,
    .rc,.rp,.semi] t)
  pure (.rejects ⟨.method,true,s,.check⟩,← take [.comma,
    .str (ascii "did not perform ArgumentsListEvaluation"),.rp,.semi] t)

def evaluated : Reader Program := fun ts => do
  let (s,t) ← invoke true (← tryStart (← ordinary (← flag "evaluated" ts)))
  guard (inner s = some .computed)
  let t ← callF (← take [.rc,.word "catch",.lp,.word "_",.rp,.lc,.rc,.rc] t)
  let t ← unchanged "evaluated" t
  pure (.rejects ⟨.ordinary,true,s,.discard⟩,← take [.rp,.semi] t)

end Read

end JsProof.Test262.EvalMeta
