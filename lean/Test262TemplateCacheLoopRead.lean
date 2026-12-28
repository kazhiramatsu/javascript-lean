import Test262TemplateCacheLoopObserve

/-!
The ordinary and dynamic loop Scripts have separate profiles. The
caller's lexical array and loop variables use fixed distinct names.
Require every message and every source assertion to parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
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
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

inductive Program where
  | ordinary (l : Code) (qs : List Probe)
  | dynamic (source : Text) (qs : List Probe)
  deriving Repr, Lean.ToExpr

def Program.eval : Program → Bool
  | .ordinary .. => false
  | .dynamic .. => true

abbrev lex := TemplateCache.lex

namespace Read

def setup (array : String) := take [.word "let",.word array,.eq,.lb,.rb,.semi,
  .word "function",.word "tag",.lp,.word "templateObject",.rp,.lc,
  .word array,.dot,.word "push",.lp,.word "templateObject",.rp,.semi,.rc]

def index : Reader Nat := fun ts => do
  let (n,t) ← TemplateSteps.Read.natural (← take [.lb] ts)
  pure (n,← take [.rb] t)

def probe (array : String) : Reader Probe := fun ts => do
  let ⟨.word method,_⟩::t ← take [.word "assert",.dot] ts | none
  guard (method = "sameValue" ∨ method = "notSameValue")
  let t ← take [.lp,.word array] t
  let (query,t) ← match t with
    | ⟨.dot,_⟩::t => do
      guard (method = "sameValue")
      let (n,t) ← TemplateSteps.Read.natural (← take [.word "length",.comma] t)
      pure (Probe.length n,t)
    | _ => do
      let (i,t) ← index t
      let (j,t) ← index (← take [.comma,.word array] t)
      guard (i < 4294967295 ∧ j < 4294967295)
      pure (Probe.compare i j (method == "sameValue"),t)
  let t ← match t with
    | ⟨.comma,_⟩::rest => do pure (← textToken rest).2
    | _ => pure t
  pure (query,← take [.rp,.semi] t)

def ordinary : Reader Program := fun ts => do
  let t ← take [.word "let",.word "a",.eq,.number 1,.semi] (← setup "templates" ts)
  let (l,t) ← TemplateCache.Read.tag (← header "i" t)
  let t ← take [.semi,.rc] t
  let (qs,t) ← ArrowBindings.Read.many (probe "templates") (t.length+1) t
  pure (.ordinary l qs,t)

def dynamic : Reader Program := fun ts => do
  let t ← header "a" (← setup "objs" ts)
  let (s,t) ← textToken (← take [.word "eval",.lp] t)
  let t ← take [.rp,.semi,.rc] t
  let (qs,t) ← ArrowBindings.Read.many (probe "objs") (t.length+1) t
  pure (.dynamic s qs,t)

def script : Reader Program
  | ts@(⟨.word "let",_⟩::⟨.word "templates",_⟩::_) => ordinary ts
  | ts => dynamic ts

end Read

def parse (dynamic : Bool) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (p.eval = dynamic)
  pure p

theorem parse_iff :
    parse dynamic ts = some p ↔ Read.script ts = some (p,[]) ∧ p.eval = dynamic := by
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

end JsProof.Test262.TemplateCacheLoop
