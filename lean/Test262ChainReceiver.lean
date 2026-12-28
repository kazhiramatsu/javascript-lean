import Test262ChainReceiverProgram

/-!
Closed syntax for optional calls after super.property and new.target. The body assignment, boolean literal, constructor order and both assertions are matched in full.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

def lex := Optional.lex

namespace Read
open AsyncFromSync (booleanToken)

def declare (ts : Tokens) : Option (Bool × Tokens) := do
  let (init,t) ← booleanToken (← take [.word "let",.word "called",.eq] ts)
  pure (init,← take [.semi,.word "let",.word "context"] t)

def body : Reader Bool := fun ts => do
  let (written,t) ← booleanToken (← take [.lc,.word "called",.eq] ts)
  pure (written,← take [.semi,.word "context",.eq,.word "this",.semi,.rc] t)

def assertions (left right : String) : Reader Bool := fun ts => do
  let t ← take [.word "assert",.lp,.word left,.same,.word right,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "called",.comma] ts
  let (expected,t) ← booleanToken t
  pure (expected,← take [.rp,.semi] t)

def parent : Reader Program := fun ts => do
  let (init,t) ← declare ts
  let t ← take [.semi,.word "class",.word "Base",.lc,.word "method",.lp,.rp] t
  let (written,t) ← body t
  let t ← take [.rc,.word "class",.word "Foo",.word "extends",.word "Base",.lc,
    .word "method",.lp,.rp,.lc,.word "super",.dot,.word "method",Optional.link,.lp,.rp,
    .semi,.rc,.rc] t
  let t ← take [.word "const",.word "foo",.eq,.word "new",.word "Foo",.lp,.rp,
    .semi,.word "foo",.dot,.word "method",.lp,.rp,.semi] t
  let (e,t) ← assertions "foo" "context" t
  pure (⟨.parent,init,written,e⟩,t)

def target : Reader Program := fun ts => do
  let t ← take [.word "const",.word "newTargetContext",.eq,.lp,.word "function",.lp,.rp,.lc] ts
  let t ← take [.word "this",.semi,.rc,.rp,.lp,.rp,.semi] (← AsyncFromSync.start "return" t)
  let (init,t) ← declare t
  let t ← take [.eq,.word "null",.semi,.word "function",.word "Base",.lp,.rp] t
  let (written,t) ← body t
  let t ← take [.word "function",.word "Foo",.lp,.word "blerg",.rp,.lc,
    .word "new",.dot,.word "target",Optional.link,.lp,.rp,.semi,.rc] t
  let t ← take [.word "Reflect",.dot,.word "construct",.lp,.word "Foo",.comma,
    .lb,.rb,.comma,.word "Base",.rp,.semi] t
  let (e,t) ← assertions "context" "newTargetContext" t
  pure (⟨.target,init,written,e⟩,t)

def script : Reader Program := fun ts => parent ts <|> target ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl


def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∀ strict, Effects strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,check_iff.mp verified⟩

end JsProof.Test262.ChainReceiver
