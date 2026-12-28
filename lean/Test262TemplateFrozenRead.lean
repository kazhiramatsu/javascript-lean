import Test262TemplateFrozenObserve
import Test262TemplateTagsRead

/-!
Complete grammar for two assignment modes and the propertyHelper profile. Descriptor booleans come from the Script. The helper is excluded from both assignment grammars.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFrozen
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
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (Holds)
open TemplateValues.Template (cooked raw frozen)

def lex (s : String) := TemplateCache.lex s

namespace Read

def receiver (useRaw : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "templateObject"] t
  if useRaw then take [.dot,.word "raw"] t else pure t

open TemplateTags.Read (finish integer noSubstitution)

def writes (useRaw : Bool) (t : Tokens) : Option Tokens := do
  take [.dot,.word "test262Prop",.eq,.word "true",.semi] (← receiver useRaw t)

def denied (raw : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  take [.rc,.rp,.semi] (← writes raw t)

def readback (raw : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] (← writes raw t)
  finish (← take [.dot,.word "test262Prop",.comma,.word "undefined"] (← receiver raw t))

def present (raw : Bool) (t : Tokens) : Option Tokens := do
  let t ← receiver raw (← take [.word "assert",.lp] t)
  finish (← take [TemplateCache.Scanner.distinct,.word (if raw then "undefined" else "null")] t)

def save := take [.lp,.word "parameter",.rp,.lc,.word "templateObject",.eq,
  .word "parameter",.semi,.rc]

def add : Reader Program := fun t => do
  let t ← take [.eq,.word "null",.semi,.word "var",.word "threwError",.eq,.word "false",
    .semi,.lp,.word "function"] t
  let (s,t) ← noSubstitution (← take [.rp] (← save t))
  let t ← present false (← take [.semi] t)
  match t with
  | ⟨.word "assert",_⟩::_ => do
    let t ← denied false t
    pure (.add true s,← denied true (← present true t))
  | _ => do
    let t ← readback true (← readback false t)
    pure (.add false s,← present true t)

def isArray (raw : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp] t
  finish (← take [.rp] (← receiver raw t))

def flag (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  AsyncFromSync.booleanToken (← take [.word name,.colon] ts)

def verify (raw : Bool) (name : String) : Reader Probe.Check := fun t => do
  let t ← receiver raw (← take [.word "verifyProperty",.lp] t)
  let t ← take [.comma,.str (ascii name),.comma,.lc] t
  let (e,t) ← flag "enumerable" t
  let (w,t) ← flag "writable" (← take [.comma] t)
  let (c,t) ← flag "configurable" (← take [.comma] t)
  let t ← AsyncFromSync.endObject t
  pure (⟨raw,ascii name,⟨e,w,c⟩⟩,← take [.rp,.semi] t)

def descriptors : Reader Program := fun t => do
  let t ← take [.word "function",.word "tag"] (← AsyncFromSync.finish t)
  let (⟨a,[(n,b)]⟩,t) ← TemplateValues.Read.literal integer (← take [.word "tag"] (← save t))
    | none
  let t ← isArray true (← take [.semi] t)
  let (x,t) ← verify false "raw" t
  let (y,t) ← verify false "0" (← isArray false t)
  let (z,t) ← verify false "length" t
  let (u,t) ← verify true "0" t
  let (v,t) ← verify true "length" t
  pure (.check a b n [x,y,z,u,v],t)

end Read

def grammar : Reader Program := fun ts => do
  let t ← take [.word "var",.word "templateObject"] ts
  match t with
  | ⟨.eq,_⟩::_ => Read.add t
  | _ => Read.descriptors t

end JsProof.Test262.TemplateFrozen
