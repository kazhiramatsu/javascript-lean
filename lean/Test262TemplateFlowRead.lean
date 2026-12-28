import Test262TemplateFlowNewRun
import Test262TemplateFlowCacheRun
import Test262TemplateFlowChainRun

/-!
Three fully consumed source forms. Chains decode every site and expected element. Constructor arguments attach to new, not to the tag. The counter grammar checks the no-line-terminator rule for site++.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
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
open TemplateTags (assign_read)

theorem New.distinct (left : New.Called true p New.initial g a)
    (right : New.Called false q a.after a.vars b) :
    a.result.id ≠ b.result.id ∧ Apart a.pointer b.pointer := by
  have unchanged : Advance a.phase a.after := left.built.advance
  have diff := (identity (TemplateCache.empty _) left.siteObject unchanged
    right.siteObject).2.2.1 (by intro eq; cases eq)
  obtain ⟨proto,_,alloc⟩ := left.built.allocated
  have old := (FunctionNew.Base.entered_at alloc).2.1
  have preserved := right.siteObject.preserves old
  have fresh := right.built.constructed.2.1
  refine ⟨?_,diff⟩
  intro same
  rw [same] at preserved
  exact nomatch preserved.symm.trans fresh

inductive Program where
  | chain (p : Chain.Program)
  | construct (p : New.Program)
  | cache (p : Cache.Program)
  deriving Lean.ToExpr

def lex := TemplateCache.lex

namespace Read

open TemplateTags.Read (integer noSubstitution same finish binding expected)

def texts : Nat → Reader (List Text)
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← textToken t
    match t with
    | ⟨.comma,_⟩::tail => do
      let (ss,t) ← texts n tail
      pure (s::ss,t)
    | ⟨.rb,_⟩::tail => pure ([s],tail)
    | _ => none

def calls : Nat → Reader (List Segment)
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← noSubstitution t
    match t with
    | ⟨.semi,_⟩::tail => pure ([s],tail)
    | _ => do
      let (ss,t) ← calls n t
      pure (s::ss,t)

def chain : Reader Program := fun ts => do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,
    .word "var",.word "expected",.eq,.lb] ts
  let (arr,t) ← texts (t.length+1) t
  let t ← take [.semi,.word "var",.word "tag",.eq,.word "function",.lp,
    .word "templateObject",.rp,.lc] t
  let t ← take [.word "templateObject",.lb,.number 0,.rb,.comma,.word "expected",
    .lb,.word "callCount",.rb,.rp,.semi,.word "callCount"] (← same t)
  let t ← take [.increment,.semi] (← AsyncFromSync.tight t)
  let t ← take [.word "tag",.semi,.rc] (← AsyncFromSync.start "return" t)
  let t ← take [.word "var",.word "result",.eq,.word "tag"] (← AsyncFromSync.finish t)
  let (sites,t) ← calls (t.length+1) t
  let (count,t) ← expected [.word "callCount"] t
  pure (.chain ⟨arr,sites,count⟩,← binding "result" "tag" t)

def observed : Reader (Option Text)
  | ⟨.word "undefined",_⟩::ts => some (none,ts)
  | ⟨.str s,_⟩::ts => some (some s,ts)
  | _ => none

def construction (first : Bool) : Reader New.Probe := fun ts => do
  let (s,t) ← noSubstitution (← take [.word "instance",.eq,.word "new",.word "tag"] ts)
  let (arg,t) ← if first then do
      let t ← take [.semi,.word "assert",.lp,.word "instance",.word "instanceof",
        .word "Constructor",.rp,.semi] t
      pure (none,t)
    else do
      let (x,t) ← textToken (← take [.lp] t)
      pure (some x,← take [.rp,.semi] t)
  let (actual,t) ← textToken (← take [.word "templateObject",.lb,.number 0,.rb,.comma]
    (← same t))
  let (want,t) ← observed (← take [.word "arg",.comma] (← same (← finish t)))
  pure (⟨s,actual,arg,want⟩,← finish t)

def construct : Reader Program := fun ts => do
  let t ← take [.word "function",.word "Constructor",.lp,.word "x",.rp,.lc,
    .word "arg",.eq,.word "x",.semi,.rc] ts
  let t ← take [.word "var",.word "tag",.eq,.word "function",.lp,.word "x",.rp,.lc,
    .word "templateObject",.eq,.word "x",.semi] t
  let t ← take [.word "Constructor",.semi,.rc,.semi,.word "var",.word "arg",.eq,
    .word "null",.semi,.word "var",.word "instance",.comma,.word "templateObject",.semi]
    (← AsyncFromSync.start "return" t)
  let (left,t) ← construction true t
  let (right,t) ← construction false t
  pure (.construct ⟨left,right⟩,t)

def site : Reader Unit := fun t => do
  let t ← AsyncFromSync.tight (← take [.word "site"] t)
  pure ((),← take [.increment] t)

def probe : Reader Cache.Probe := fun t => do
  let (n,t) ← integer (← take [.word "assert",.lp,.word "cache",.lb] t)
  let ⟨op,_⟩::t ← take [.rb] t | none
  guard (op = .same ∨ op = TemplateCache.Scanner.distinct)
  pure (⟨n,op == .same⟩,← take [.word "expect",.rp,.semi] t)

def twice := take [.word "sameSite",.lp,.rp,.semi,.word "sameSite",.lp,.rp,.semi]

def cache : Reader Program := fun ts => do
  let (n,t) ← integer (← take [.word "var",.word "expect",.semi,.word "var",.word "cache",
    .eq,.lb,.rb,.semi,.word "var",.word "site",.eq] ts)
  let t ← take [.semi,.word "function",.word "sameSite",.lp,.rp,.lc,.word "tag"] t
  let (⟨s,[((),z)]⟩,t) ← TemplateValues.Read.literal site t | none
  let t ← take [.semi,.rc,.word "function",.word "tag",.lp,.word "parameter",.rp,.lc,
    .word "if",.lp,.bang,.word "expect",.rp,.lc,.word "expect",.eq,.word "parameter",
    .semi,.rc,.word "cache",.dot,.word "push",.lp,.word "parameter",.rp,.semi,.rc] t
  let t ← take [.word "tag"] (← twice t)
  let (⟨x,[(m,y)]⟩,t) ← TemplateValues.Read.literal integer t | none
  let (a,t) ← probe (← twice (← take [.semi] t))
  let (b,t) ← probe t
  let (c,t) ← probe t
  let (d,t) ← probe t
  let (e,t) ← probe t
  pure (.cache ⟨n,[s,z],[x,y],m,[a,b,c,d,e]⟩,t)

def script : Reader Program := fun ts =>
  match ts with
  | ⟨.word "function",_⟩::_ => construct ts
  | ⟨.word "var",_⟩::⟨.word "expect",_⟩::_ => cache ts
  | _ => chain ts

end Read

end JsProof.Test262.TemplateFlow
