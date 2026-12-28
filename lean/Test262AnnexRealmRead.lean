import Test262AnnexRealmTransfer

/-!
Parse the outer Script and both nested bodies from their original tokens. All literal chunks are concatenated and rescanned. The sole assertion compares the caller's identifier read after the second Script completes. The two mode proofs share a comparison and retain their different heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexRealm
open GeneratorMeta (num key str repack unpack)
open AnnexEval (V)
open LexicalInit (Store reserve install initialized)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Text)
open AnnexEval (Literal Reader)
open AsyncFromSync (take)
open AnnexConflict (Decoded textArgument text_sound)

def direct (ts : Tokens) : Option (Unit × Tokens) := do
  let t ← take [.word "if",.lp,.word "true",.rp,.lc,.word "function",
    .word "test262Fn",.lp,.rp,.lc,.rc,.rc] ts
  pure ((),t)

def subsequent : Reader Literal := fun ts => do
  let t ← take [.word "let",.word "test262Fn",.eq] ts
  let (v,t) ← AnnexEval.literal t
  pure (v,← take [.semi] t)

structure Source where
  eval : List Text
  scriptText : List Text
  expected : Literal
  deriving Lean.ToExpr

def source (ts : Tokens) : Option Source := do
  let (eval,t) ← AnnexEval.actual ts
  let t ← take [.word "$262",.dot,.word "evalScript",.lp] t
  let (scriptText,t) ← AnnexEval.pieces t
  let (expected,[]) ← AnnexBinding.claim [.word "test262Fn"] (← take [.rp,.semi] t) | none
  pure ⟨eval,scriptText,expected⟩

structure Program where
  input : Source
  value : Literal
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let r ← source ts
  let _ ← textArgument direct r.eval
  let v ← textArgument subsequent r.scriptText
  pure ⟨r,v⟩

structure Linked (ts : Tokens) (p : Program) : Prop where
  outside : source ts = some p.input
  firstBody : Decoded direct p.input.eval ()
  secondBody : Decoded subsequent p.input.scriptText p.value

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨_,raw,ok⟩ := unpack ok
  obtain ⟨⟨⟩,one,ok⟩ := unpack ok
  obtain ⟨_,two,eq⟩ := unpack ok
  cases eq
  exact ⟨raw,text_sound one,text_sound two⟩

def check (p : Program) := Properties.same p.value.value p.input.expected.value

def Observed (strict : Bool) (p : Program) :=
  Transfer strict p.value.value ∧
  run strict p.value.value =
    some (p.input.expected.value,boundGlobal (prior strict) p.value.value)

theorem check_iff {p} (strict) : check p = true ↔ Observed strict p := by
  rw [check,Properties.same_iff]
  have ran := transferred strict p.value.value
  constructor
  · intro eq
    exact ⟨transfer ..,ran.trans (by rw [eq])⟩
  · intro ok
    exact (Prod.mk.inj (Option.some.inj (ran.symm.trans ok.2))).1

end JsProof.Test262.AnnexRealm
