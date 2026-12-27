import Test262DynamicThisReceiver
import Test262DynamicArgumentLoad
import Test262DynamicReuseRead

/-!
Read a full async function and a call through its own name. The source must include await import(this), two namespace observations, one string receiver, both handlers of then and the final catch. Preserve the restricted line break between async and function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicThis
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (name take)
open DynamicArgument (Claim guard_ok)
open Objects.Assign (bind_some_iff)

structure Program where
  fn : String
  localName : String
  first : Claim
  second : Claim
  path : Text
  deriving Repr

def enterAsync (ts : Tokens) : Option (String × String × Tokens) := do
  let ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: t := ts | none
  let (f,t) ← name t
  let (ns,t) ← name (← take [.lp,.rp,.lc,.word "const"] t)
  guard (f != ns)
  let t ← take [.eq,.word "await",.word "import",.lp,.word "this",.rp,.semi] t
  pure (f,ns,t)

def readClaim (ns : String) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word ns,.dot] ts
  let ⟨.word k,_⟩ :: ⟨.comma,_⟩ :: t := t | none
  guard (identifier k || k == "default")
  let (d,t) ← ModuleLive.Parse.literal t
  return (⟨k,d⟩,← DynamicReuse.Read.message t)

def launch (f : String) (ts : Tokens) : Option Text := do
  let ⟨.str path,_⟩ :: t ← take [.rc,.word f,.dot,.word "call",.lp] ts | none
  let [] ← take [.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,
    .dot,.word "catch",.lp,.word "$DONE",.rp,.semi] t | none
  pure path

def parse (ts : Tokens) : Option Program := do
  let (f,ns,t) ← enterAsync ts
  let (first,t) ← readClaim ns t
  let (second,t) ← readClaim ns t
  let path ← launch f t
  pure ⟨f,ns,first,second,path⟩

def script (strict : Bool) (source : String) := Runtime.tokenize strict source >>= parse

structure Parsed (strict : Bool) (source : String) (p : Program) : Prop where
  read : script strict source = some p
  allSource : ∃ ts u v w, Runtime.Lex.Scanned true true (bytes source) ts ∧
    enterAsync ts = some (p.fn,p.localName,u) ∧
    readClaim p.localName u = some (p.first,v) ∧ readClaim p.localName v = some (p.second,w) ∧
    launch p.fn w = some p.path

theorem parsed {source p} (h : script false source = some p) (strict : Bool) :
    Parsed strict source p := by
  obtain ⟨ts,raw,ok⟩ := bind_some_iff.mp h
  have same : Runtime.tokenize strict source = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict _).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,same,ok⟩,?_⟩
  unfold parse at ok
  obtain ⟨⟨f,ns,u⟩,bind,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨a,v⟩,one,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨b,w⟩,two,ok⟩ := bind_some_iff.mp ok
  obtain ⟨path,call,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨ts,u,v,w,Runtime.tokenize_sound same,bind,one,two,call⟩

end JsProof.Test262.DynamicThis
