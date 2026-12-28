import Test262EvalStrictnessCheck
import Test262FunctionNewRead

/-!
The whole Script recognizes exactly three outer observation patterns. The mode is supplied separately, including the two different caller modes for byte-identical strict block eval bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

open FunctionNew.Read (Reader)

def lex := AsyncFromSync.lexAll

namespace Read

def source (direct : Bool) : Reader Text := fun ts => do
  let call : List Lexeme := if direct then [.word "eval"] else [.lp,.number 0,.comma,.word "eval",.rp]
  let (arg,ts) ← textToken (← take (call ++ [.lp]) ts)
  pure (arg,← take [.rp,.semi] ts)

def scopeProbe : Reader Scenario := fun ts => do
  let ts ← take [.word "var",.word "err",.semi] ts
  let direct := match ts with
    | ⟨.word "eval",_⟩ :: _ => true
    | _ => false
  let (text,ts) ← source direct ts
  let ts ← take [.word "try",.lc,.word "f",.semi,.rc,.word "catch",.lp,.word "exception",.rp,
    .lc,.word "err",.eq,.word "exception",.semi,.rc] ts
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "err",.dot,.word "constructor",
    .comma,.word "ReferenceError",.rp,.semi] ts
  pure (.scopeProbe direct text,ts)

def strictProbe : Reader Scenario := fun ts => do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (text,ts) ← source true ts
  pure (.strictProbe text,← take [.rc,.rp,.semi] ts)

def increment : Reader Increment := fun ts => do
  let (text,ts) ← source false ts
  let (n,ts) ← numberToken (← take [.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] ts)
  pure (⟨text,n⟩,← take [.rp,.semi] ts)

def sequence : Reader Scenario := fun ts => do
  let (x,ts) ← increment (← take [.word "var",.word "count",.eq,.number 0,.semi] ts)
  let (y,ts) ← increment ts
  let (z,ts) ← increment ts
  pure (.sequence x y z,ts)

def script : Reader Scenario := fun ts => scopeProbe ts <|> strictProbe ts <|> sequence ts

def admitted : Mode → Scenario → Bool
  | .both,.strictProbe _ | .both,.scopeProbe false _ => true
  | .strict,.sequence .. | .strict,.scopeProbe true _ | .sloppy,.scopeProbe true _ => true
  | _,_ => false

end Read

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (Read.admitted m p)
  pure ⟨m,p⟩

theorem read_iff {m ts p} : read m ts = some p ↔
    Read.script ts = some (p.test,[]) ∧ Read.admitted m p.test = true ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨t,tail⟩,parsed,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,allowed,ok⟩ := unpack ok
      cases ok
      exact ⟨parsed,ScopeEval.allowed allowed,rfl⟩
    | cons => cases ok
  · rintro ⟨parsed,allowed,rfl⟩
    exact repack parsed (repack (show _ = some () by simp [guard,allowed]) rfl)

end JsProof.Test262.EvalStrictness
