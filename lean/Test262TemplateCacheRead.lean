import Test262TemplateCacheProof

/-!
Two source families. The first writes a saved slot before testing it.
The second performs both non-null tests on previousObject. Strict
inequality is a single punctuator. The request for code generation is
checked independently of the expected identity assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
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
open Invoke (Code Env Arg closure allocated invoke Called invoke_iff)

namespace Read
open AsyncFromSync (start finish)

def definition := take [.word "function",.word "tag",.lp,.word "templateObject",.rp,.lc,
  .word "previousObject",.eq,.word "templateObject",.semi,.rc]

def initNull (x : String) := take [.word "var",.word x,.eq,.word "null",.semi]
def clear := take [.word "previousObject",.eq,.word "null",.semi]
def saveFirst := take [.word "firstObject",.eq,.word "previousObject",.semi]
def test (x y : String) :=
  take [.word "assert",.lp,.word x,Scanner.distinct,.word y,.rp,.semi]

def prelude : Reader Globals := fun ts => do
  let t ← definition ts
  let t ← take [.word "var",.word "a",.eq,.number 1,.semi] t
  let (g,t) := match take [.word "var",.word "b",.eq,.number 2,.semi] t with
    | some t => (Globals.two,t)
    | none => (.one,t)
  pure (g,← initNull "previousObject" (← initNull "firstObject" t))

def factoryCall :=
  take [.word "factory",.lp,.rp,.lp,.rp,.semi]

def namedCall :=
  take [.word "runTemplate",.lp,.rp,.semi]

def first : Reader (Caller × Code) := fun ts => do
  match ts with
  | ⟨.word "function",_⟩::⟨.word "factory",_⟩::t => do
    let t ← start "return" (← take [.lp,.rp,.lc] t)
    let (code,t) ← tag (← take [.word "function",.lp,.rp,.lc] t)
    let t ← finish (← take [.semi,.rc] t)
    pure ((.factory,code),← factoryCall (← take [.rc] t))
  | ⟨.word "function",_⟩::⟨.word "runTemplate",_⟩::t => do
    let (code,t) ← tag (← take [.lp,.rp,.lc] t)
    pure ((.named,code),← namedCall (← take [.semi,.rc] t))
  | t => do
    let (code,t) ← tag t
    pure ((.script,code),← take [.semi] t)

def later : Caller → Reader Later
  | .factory,t => do pure (.same,← factoryCall t)
  | .named,t => do pure (.same,← namedCall t)
  | .script,⟨.word "eval",_⟩::t => do
    let (s,t) ← textToken (← take [.lp] t)
    pure (.direct s,← take [.rp,.semi] t)
  | .script,⟨.lp,_⟩::t => do
    let t ← take [.word "new",.word "Function",.lp,.str (ascii "tag"),.comma,
      .str (ascii "a"),.comma,.str (ascii "b"),.comma] t
    let (s,t) ← textToken t
    let t ← take [.rp,.rp,.lp,.word "tag",.comma,.number 1,.comma,.number 2,.rp,.semi] t
    pure (.construct s,t)
  | .script,t => do
    let (code,t) ← tag t
    pure (.another code,← take [.semi] t)

def comparison : Reader Bool := fun ts => do
  let ⟨.word which,_⟩::t ← take [.word "assert",.dot] ts | none
  guard (which = "sameValue" ∨ which = "notSameValue")
  let t ← take [.lp,.word "previousObject",.comma,.word "firstObject"] t
  let t ← match t with
    | ⟨.comma,_⟩::rest => do pure (← textToken rest).2
    | _ => pure t
  pure (which == "sameValue",← take [.rp,.semi] t)

def ordinary : Reader Program := fun ts => do
  let (vars,t) ← prelude ts
  let ((caller,body),t) ← first t
  let t ← clear (← test "firstObject" "null" (← saveFirst t))
  let (next,t) ← later caller t
  let (same,t) ← comparison t
  pure (⟨vars,caller,body,next,false,same⟩,t)

def twoTags : Reader Program := fun ts => do
  let t ← definition (← initNull "firstObject" (← initNull "previousObject" ts))
  let (body,t) ← tag t
  let t ← test "previousObject" "null" (← take [.semi] t)
  let (next,t) ← tag (← clear (← saveFirst t))
  let t ← test "previousObject" "null" (← take [.semi] t)
  pure (⟨.none,.script,body,.another next,true,false⟩,← test "firstObject" "previousObject" t)

def script : Reader Program
  | ts@(⟨.word "var",_⟩::_) => twoTags ts
  | ts => ordinary ts

end Read

def parse (dynamic : Bool) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (p.later.dynamic = dynamic)
  pure p

theorem parse_iff :
    parse dynamic ts = some p ↔ Read.script ts = some (p,[]) ∧ p.later.dynamic = dynamic := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,read,ok⟩ := unpack ok
    cases t with
    | nil =>
      obtain ⟨_,checked,ok⟩ := unpack ok
      cases ok
      exact ⟨read,allowed checked⟩
    | cons => cases ok
  · rintro ⟨read,enabled⟩
    exact repack read (repack (permit enabled) rfl)

end JsProof.Test262.TemplateCache
