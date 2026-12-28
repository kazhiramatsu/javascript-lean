import Test262TemplateTagsMember
import Test262TemplateTagsBody

/-!
Full source grammar with restricted productions for return, postfix increment and arrow. Function and object bindings are fixed. Template contents, substitution order and tested values are decoded from source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTags
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open TemplateSteps (collect collect_iff Collected)

inductive Program where
  | list (script : Arguments.Script)
  | pair (undef : Bool) (x y : Segment)
  | member (x : Segment)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .pair true .. => .strict
  | .pair false .. => .sloppy
  | _ => .both

def lex := TemplateCache.lex

namespace Read

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def finish : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def integer : Reader Nat := fun ts => do
  let (n,t) ← numberToken ts
  guard (n ≤ 9007199254740991)
  pure (n,t)

def expression : Reader Term
  | ⟨.word "fn",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.call,t)
  | ⟨.word x,_⟩::t => do
    guard (x = "number" ∨ x = "string" ∨ x = "object" ∨ x = "fn")
    pure (.load x,t)
  | _ => none

def noSubstitution : Reader Segment := fun t => do
  let (⟨s,[]⟩,tail) ← TemplateValues.Read.literal (A := Term) (fun _ => none) t | none
  pure (s,tail)

def expected (xs : List Lexeme) : Reader Nat := fun t => do
  let (n,t) ← integer (← take (xs ++ [.comma]) (← same t))
  pure (n,← finish t)

def binding (x y : String) (t : Tokens) := do
  finish (← take [.word x,.comma,.word y] (← same t))

def comparisons : Reader Text := fun t => do
  let t ← binding "n" "number" t
  let t ← binding "s" "string" t
  let t ← binding "o" "object" t
  let t ← binding "f" "fn" t
  let (s,t) ← textToken (← take [.word "r",.comma] (← same t))
  pure (s,← finish t)

def manyParams : List Lexeme := [.word "site",.comma,.word "n",.comma,.word "s",.comma,
  .word "o",.comma,.word "f",.comma,.word "r"]

def introTag : Reader Bool := fun t => do
  let t ← take [.word "calls",.eq,.number 0,.semi,.lp,.word "function",.lp] t
  match t with
  | ⟨.rp,_⟩::⟨.lc,_⟩::⟨.word "return",_⟩::_ => do
    let t ← AsyncFromSync.start "return" (← take [.rp,.lc] t)
    pure (true,← take [.word "function",.lp] t)
  | _ => pure (false,t)

def probe (many : Bool) : Reader (Arguments.Probe × Text) := fun t => do
  let (factory,t) ← introTag t
  let t ← take ((if many then manyParams else []) ++ [.rp,.lc,.word "calls"]) t
  let t ← take [.increment,.semi] (← AsyncFromSync.tight t)
  let (ret,t) ← if many then comparisons t else pure ([],t)
  let (arity,t) ← expected [.word "arguments",.dot,.word "length"] t
  let t ← take (if factory then [.rc,.semi,.rc,.rp,.lp,.rp] else [.rc,.rp]) t
  let (l,t) ← TemplateValues.Read.literal expression t
  let (calls,t) ← expected [.word "calls"] (← take [.semi] t)
  pure ((⟨factory,l,arity,calls⟩,ret),t)

def args : Reader Program := fun t => do
  let (n,t) ← integer (← take [.word "var",.word "number",.eq] t)
  let (s,t) ← textToken (← take [.semi,.word "var",.word "string",.eq] t)
  let t ← take [.semi,.word "var",.word "object",.eq,.lc,.rc,.semi,.word "function",
    .word "fn",.lp,.rp,.lc] t
  let (r,t) ← textToken (← AsyncFromSync.start "return" t)
  let ((a,_),t) ← probe false (← take [.semi,.rc,.word "var",.word "calls",.semi] t)
  let ((b,expected),t) ← probe true t
  pure (.list ⟨n,s,r,expected,a,b⟩,t)

def body := take [.lc,.word "context",.eq,.word "this",.semi,.rc]

def member : Reader Program := fun t => do
  let t ← take [.word "var",.word "context",.semi,.word "var",.word "obj",.eq,.lc,
    .word "fn",.colon,.word "function",.lp,.rp] t
  let (s,t) ← noSubstitution (← take [.rc,.semi,.word "obj",.dot,.word "fn"] (← body t))
  pure (.member s,← binding "context" "obj" (← take [.semi] t))

def factory (arrow : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "fn",.eq,.word "function",.lp,.rp,.lc] ts
  let t ← AsyncFromSync.start "return" t
  let t ← if arrow then do
      let t ← AsyncFromSync.tight (← take [.lp,.rp] t)
      take [.arrow] t
    else take [.word "function",.lp,.rp] t
  take [.semi,.rc,.semi] (← body t)

def assertion : Reader (Bool × Segment) := fun t => do
  let (s,t) ← noSubstitution (← take [.word "fn",.lp,.rp] t)
  let ⟨.word name,_⟩::t ← take [.word "context",.comma] (← same (← take [.semi] t)) | none
  guard (name = "undefined" ∨ name = "this")
  pure ((name == "undefined",s),← finish t)

def clear := take [.word "context",.eq,.word "null",.semi]

def pair : Reader Program := fun t => do
  let t ← clear (← take [.word "var"] t)
  let t ← factory false (← take [.word "var"] t)
  let ((first,x),t) ← assertion t
  let ((second,y),t) ← assertion (← clear (← factory true t))
  guard (first = second)
  pure (.pair first x y,t)

end Read

def grammar : Reader Program
  | ⟨.word "var",line⟩::⟨.word "number",h⟩::t =>
    Read.args (⟨.word "var",line⟩::⟨.word "number",h⟩::t)
  | ⟨.word "var",line⟩::⟨.word "context",h⟩::⟨.semi,b⟩::t =>
    Read.member (⟨.word "var",line⟩::⟨.word "context",h⟩::⟨.semi,b⟩::t)
  | t => Read.pair t

end JsProof.Test262.TemplateTags
