import Test262ActivationScopeRun
import Test262StringPairRead

/-!
Only block and switch lexical declaration forms are admissible. Each catch updates exactly one distinct global. The two parameter patterns have distinct binding sites. Only a direct call on an empty ordinary object enters the modeled parameter frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ActivationScope
open GeneratorMeta (V key ascii num str flag unpack repack)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Reader)
open ObjectBox (World put)
open CompoundEnv (referenceError referenceMatch)

open AsyncFromSync (take textToken)

abbrev lex := StringPair.lex

def ctor (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name] ts
  take [.dot,.word "constructor",.comma,.word "ReferenceError",.rp,.semi] t

def block : Reader Program := fun ts => do
  let t ← take [.word "var",.word "err1",.comma,.word "err2",.semi] ts
  let t ← AnnexLocal.monitor "err1" (← take [.lp,.word "function",.lp,.rp,.lc] t)
  let (form,t) ← AnnexBinding.voidBranch t
  let b ← match form with
    | .block => some Branch.block
    | .selectedCase => some .selected
    | .fallback => some .fallback
    | _ => none
  let t ← take [.rc,.lp,.rp,.rp,.semi] (← AnnexLocal.monitor "err2" t)
  pure (.block b,← ctor "err2" (← ctor "err1" t))

def Position.name : Position → String
  | .computed => "evalInComputedPropertyKey"
  | .fallback => "evalInPropertyInitializer"

def opener : Reader Position
  | ⟨.word "evalInComputedPropertyKey",_⟩::t => some (.computed,t)
  | ⟨.word "evalInPropertyInitializer",_⟩::t => some (.fallback,t)
  | _ => none

def target (position : Position) : Reader Text := fun ts => do
  let t ← take [.lp,.lc] ts
  let t ← match position with
    | .computed => take [.lb] t
    | .fallback => take [.word "a",.colon,.word "ignored",.eq] t
  let (s,t) ← textToken (← take [.word "eval",.lp] t)
  let t ← match position with
    | .computed => take [.rp,.rb,.colon,.word "ignored"] t
    | .fallback => take [.rp] t
  pure (s,← take [.rc,.rp,.lc] t)

def parameters : Reader Program := fun ts => do
  let (outer,t) ← textToken (← take [.word "var",.word "x",.eq] ts)
  let (p,t) ← opener (← take [.semi,.word "function"] t)
  let (argument,t) ← target p t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "x",.comma] t
  let (value,t) ← textToken t
  let t ← take [.rp,.semi,.rc,.word p.name,.lp,.lc,.rc,.rp,.semi] t
  pure (.parameter ⟨p,argument,outer,value⟩,t)

def readProgram (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "x",_⟩::_ => parameters ts
  | _ => block ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ActivationScope
