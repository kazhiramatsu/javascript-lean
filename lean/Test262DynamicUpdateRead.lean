import Test262DynamicUpdateSecond
import Test262DynamicCoerceRead
import Test262DynamicIndirectRead

/-!
The host property holds the arrow, while the first module's anonymous default function performs the delayed import. Check both lexical locations and the full source order. No rebinding of the generated function's target, alias confusion, newline after return, or collision with the top-level Script function is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine name)
open Objects.Assign (bind_some_iff)
open DynamicReuse.Read (literal)
open DynamicIndirect (finalCheck)

def publish (ts : Tokens) : Option (String × String × String × Tokens) := do
  let (.functionCall,t) ← ModuleGlobal.Read.global ts | none
  let (key,t) ← name (← take [.dot] t)
  let (parameter,t) ← name (← take [.eq] t)
  let (field,t) ← name (← DynamicSyntax.Read.arrow t)
  guard (field != parameter)
  let t ← take [.eq,.word parameter,.semi] t
  return (key,parameter,field,t)

def deferred (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "export",.word "default",.word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let (path,t) ← literal t
  return (path,← take [.semi,.rc] t)

def provider (file : String) (ts : Tokens) : Option Provider := do
  let (key,parameter,field,t) ← publish ts
  let (path,t) ← deferred t
  let t ← take [.word "export",.word "var",.word field,.eq] t
  let (value,t) ← ModuleLive.Parse.literal t
  let [] ← take [.semi] t | none
  return ⟨file,key,parameter,field,value,path⟩

def consumer (file : String) (ts : Tokens) : Option Consumer := do
  let (alias,t) ← name (← take [.word "var"] ts)
  let (.functionCall,t) ← ModuleGlobal.Read.global (← take [.eq] t) | none
  let (key,t) ← name (← take [.semi,.word alias,.dot] t)
  let (arg,t) ← ModuleLive.Parse.literal (← take [.lp] t)
  let t ← take [.rp,.semi,.word "export",.word "default"] t
  let (value,t) ← ModuleLive.Parse.literal t
  let [] ← take [.semi] t | none
  return ⟨file,alias,key,arg,value⟩

def dependency {α : Type} (parse : String → Tokens → Option α) (f : Modules.File) :=
  Modules.tokenizeModule f.source >>= parse f.name

theorem read_source {α : Type} {parse : String → Tokens → Option α} {f v}
    (ok : dependency parse f = some v) :
    ∃ ts, Runtime.Lex.Scanned false true (bytes f.source) ts ∧ parse f.name ts = some v := by
  obtain ⟨ts,source,parsed⟩ := bind_some_iff.mp ok
  exact ⟨ts,Modules.tokenized source,parsed⟩

structure Program where
  path : Text
  before : Datum
  after : Datum
  result : Datum
  deriving Repr

def call (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let (y,t) ← DynamicCoerce.binder (← take [.word "const"] ts)
  let t ← take [.eq,.word "await",.word x,.dot,.word "default",.lp,.rp,.semi] t
  return (y,t)

def parse (p : Provider) (ts : Tokens) : Option Program := do
  let (fn,t) ← DynamicCoerce.header ts
  guard (fn != p.property)
  let (x,path,t) ← DynamicCoerce.request t
  let (first,t) ← finalCheck x p.field t
  let (y,t) ← call x t
  guard (x != y && x != fn && y != fn)
  let (last,t) ← finalCheck x p.field t
  let (result,t) ← finalCheck y "default" t
  let [] ← take [.rc,.word "asyncTest",.lp,.word fn,.rp,.semi] t | none
  return ⟨path,first,last,result⟩

def script (strict : Bool) (p : Provider) (text : String) := Runtime.tokenize strict text >>= parse p

structure Parsed (strict : Bool) (p : Provider) (text : String) (q : Program) : Prop where
  source : script strict p text = some q
  order : ∃ ts f x y a b c d e u,
    Runtime.Lex.Scanned true true (bytes text) ts ∧
    DynamicCoerce.header ts = some (f,a) ∧ (f != p.property) = true ∧
    DynamicCoerce.request a = some (x,q.path,b) ∧
    finalCheck x p.field b = some (q.before,c) ∧ call x c = some (y,d) ∧
    (x != y && x != f && y != f) = true ∧
    finalCheck x p.field d = some (q.after,e) ∧ finalCheck y "default" e = some (q.result,u) ∧
    take [.rc,.word "asyncTest",.lp,.word f,.rp,.semi] u = some []

theorem both {text p q} (ok : script false p text = some q) (strict : Bool) : Parsed strict p text q := by
  obtain ⟨ts,raw,steps⟩ := bind_some_iff.mp ok
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict text).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,source,steps⟩,?_⟩
  unfold parse at steps
  obtain ⟨⟨f,a⟩,head,steps⟩ := bind_some_iff.mp steps
  obtain ⟨_,fresh,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨x,path,b⟩,request,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨first,c⟩,before,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨y,d⟩,called,steps⟩ := bind_some_iff.mp steps
  obtain ⟨_,names,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨last,e⟩,after,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨result,u⟩,other,steps⟩ := bind_some_iff.mp steps
  obtain ⟨tail,ending,steps⟩ := bind_some_iff.mp steps
  cases tail with
  | cons => cases steps
  | nil =>
    cases steps
    exact ⟨ts,f,x,y,a,b,c,d,e,u,Runtime.tokenize_sound source,head,
      DynamicArgument.guard_ok fresh,request,before,called,DynamicArgument.guard_ok names,
      after,other,ending⟩

end JsProof.Test262.DynamicUpdate
