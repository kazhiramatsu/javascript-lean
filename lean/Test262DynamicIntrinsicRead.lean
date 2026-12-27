import Test262DynamicIntrinsicProbe
import Test262DynamicReuseRead

/-!
Consume the complete caller. The original declaration, privileged helper write and dynamic import precede every comparison. Both const declarations must avoid the helper and its backing storage, including later declarations whose TDZ would shadow an earlier read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIntrinsic
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name sameLine)
open DynamicReuse.Read (declaration message)
open DynamicActive.Intrinsic (ascii)

def free (x : String) : Bool :=
  x != "fnGlobalObject" && x != "__globalObject"

def same (words : List Lexeme) (ts : Tokens) : Option Tokens := do
  message (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ words) ts)

def methodEq (a x : String) (m : Method) : List Lexeme :=
  [.word x,.dot,.word m.field,.comma,.word a,.dot,.word "prototype",.dot,.word m.field]

def ownEq (x : String) (m : Method) : List Lexeme :=
  [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",.dot,.word "call",
    .lp,.word x,.comma,.str (ascii m.field),.rp,.comma,.word "false"]

def checks (a x : String) (ts : Tokens) : Option Tokens := do
  let t ← same [.word x,.dot,.word "constructor",.comma,.word a] ts
  let t ← same [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp,.comma,
    .word a,.dot,.word "prototype"] t
  let t ← same (methodEq a x .thenFn) t
  let t ← same (methodEq a x .catchFn) t
  let t ← same (methodEq a x .finallyFn) t
  let t ← same (ownEq x .thenFn) t
  let t ← same (ownEq x .catchFn) t
  same (ownEq x .finallyFn) t

def parse (ts : Tokens) : Option Program := do
  let (original,t) ← name (← take [.word "const"] ts)
  guard (free original)
  let t ← take [.eq,.word "Promise",.semi,.word "fnGlobalObject",.lp,.rp,.dot,
    .word "Promise",.eq,.word "function",.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let ⟨.str body,_⟩ :: t := t | none
  let (x,path,t) ← declaration (← take [.semi,.rc,.semi] t)
  guard (free x && x != original)
  let [] ← checks original x t | none
  return ⟨original,body,x,path⟩

def readSource (strict : Bool) (source : String) : Option Program := do
  parse (← Runtime.tokenize strict source)

theorem decoded {strict source p} (h : readSource strict source = some p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse ts = some p := by
  obtain ⟨ts,read,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Runtime.tokenize_sound read,ok⟩

theorem both {source p} (ok : readSource false source = some p) :
    ∀ strict, readSource strict source = some p := by
  intro strict
  cases strict with
  | false => exact ok
  | true => unfold readSource; rw [Runtime.tokenize_strict]; exact ok

end JsProof.Test262.DynamicIntrinsic
