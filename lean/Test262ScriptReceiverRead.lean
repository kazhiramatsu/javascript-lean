import Test262ScriptReceiverDynamic
import ObjectDynamicFunction
import Test262DynamicLengthLex

/-!
Parse the complete statement and its failure branch. Decode a single Function argument separately and consume its entire token stream. The only nested direct eval text is exactly the receiver keyword.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScriptReceiver
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open TopLevel (varProperty)
open GeneratorMeta (hidden fn unpack repack)
open SimpleFormal (Created created)


abbrev lex := DynamicLength.lexAll

inductive Program where
  | scriptThis
  | declared (setter : Bool)
  | compiled (setter : Bool) (first second : Text)
  deriving Repr, Lean.ToExpr

def readReceiver (nested : Bool) (ts : Tokens) :=
  if nested then take [.word "eval",.lp,.str current,.rp] ts
  else take [.word "this"] ts

def body (setter nested : Bool) (ts : Tokens) : Option (Unit × Tokens) := do
  let ts ← if setter then take [.word "this",.dot,.word "THIS",.eq] ts
    else tight (← take [.word "return"] ts)
  pure ((),← readReceiver nested ts)

def readTop (ts : Tokens) : Option Program := do
  let [] ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "this",
    .comma,.word "undefined",.rp,.semi] ts | none
  pure .scriptThis

def methodTokens := [Lexeme.dot,.word "THIS",.dot,.word "toString",.lp,.rp]

def invoke (setter dynamic : Bool) (name : String) (ts : Tokens) : Option Tokens := do
  if setter then
    let ts ← if dynamic then take [.word "MyObject"] ts
      else take [.lp,.word "new",.word name,.lp,.rp,.rp] ts
    take methodTokens ts
  else take [.word name,.lp,.rp] ts

def validation (setter dynamic : Bool) (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← invoke setter dynamic name (← take [.word "if",.lp] ts)
  let expected := if setter then Lexeme.str (ascii "[object Object]") else Lexeme.word "this"
  let ts ← take [.word "#neq",expected,.rp,.lc,.word "throw"] ts
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] (← tight ts))
  let ts ← invoke setter dynamic name (← take [.plus,.lp] ts)
  take [.rp,.rp,.semi,.rc] ts

def ordinaryOne (setter nested : Bool) (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word name,.lp,.rp,.lc] ts
  let (_,ts) ← body setter nested ts
  validation setter false name (← take [.rc] ts)

def declarations (setter : Bool) (ts : Tokens) : Option Program := do
  let ts ← ordinaryOne setter false (firstName setter) ts
  let [] ← ordinaryOne setter true (lastName setter) ts | none
  pure (.declared setter)

def dynamicOne (setter first : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← if first then take [.word "var"] ts else pure ts
  let (v,ts) ← textToken (← take [.word "MyFunction",.eq,.word "new",.word "Function",.lp] ts)
  let ts ← take [.rp,.semi] ts
  let ts ← if setter then do
      let ts ← if first then take [.word "var"] ts else pure ts
      take [.word "MyObject",.eq,.word "new",.word "MyFunction",.lp,.rp,.semi] ts
    else pure ts
  pure (v,← validation setter true "MyFunction" ts)

def dynamicPair (setter : Bool) (ts : Tokens) : Option Program := do
  let (a,ts) ← dynamicOne setter true ts
  let (b,[]) ← dynamicOne setter false ts | none
  pure (.compiled setter a b)

def parse (ts : Tokens) :=
  readTop ts <|> declarations false ts <|> declarations true ts <|>
    dynamicPair false ts <|> dynamicPair true ts

def identity : DynamicFunction.Action Unit Unit Text Text := fun _ s => some (.ok s,())

def interior (setter nested : Bool) (src : Text) :=
  AnnexConflict.textArgument (body setter nested) [src]

structure Compiled (setter nested : Bool) (src : Text) : Prop where
  prepared : DynamicFunction.Prepared identity identity () [src] (.ok ⟨[],src⟩,())
  tokens : AnnexConflict.Decoded (body setter nested) [src] ()
  parsed : interior setter nested src = some ()

theorem compiled_iff {setter nested src} :
    (interior setter nested src).isSome = true ↔ Compiled setter nested src := by
  constructor
  · intro ok
    cases h : interior setter nested src with
    | none => rw [h] at ok;cases ok
    | some v =>
      cases v
      exact ⟨DynamicFunction.prepare_iff.mp rfl,AnnexConflict.text_sound h,h⟩
  · intro ok
    rw [ok.parsed]
    rfl

end JsProof.Test262.ScriptReceiver
