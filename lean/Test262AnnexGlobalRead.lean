import Test262AnnexGlobalEffects
import Test262TemplateValuesLex

/-!
Consume the complete Script. The host route requires three ordered untagged no-substitution templates whose raw and cooked code units agree. Each is independently rescanned as an ASCII Script and must parse to its end, including descriptor flags, restoration options and assertion expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)
open Values (Text)
open AnnexBinding (claim)
open AnnexConflict (textArgument Decoded text_sound)

abbrev lex := TemplateValues.lex

def aliasVar := take [.word "var",.word "global",.eq,.word "fnGlobalObject",.lp,.rp,.semi]

def fromFlags : Flags → Option Initial
  | ⟨true,false⟩ => some .fixed
  | ⟨false,true⟩ => some .hidden
  | _ => none

def definition : Reader Initial := fun ts => do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "global",.comma] ts
  let t ← take [.str (ascii "f"),.comma,.lc,.word "value",.colon,.str (ascii "x"),.comma] t
  let (shape,t) ← AnnexOverwrite.attributes t
  let k ← fromFlags shape
  pure (k,← take [.rp,.semi] t)

def argument : Reader Text := fun ts => do
  let t ← take [.word "$262",.dot,.word "evalScript",.lp] ts
  let ((s,.final),t) ← TemplateValues.Read.segment true t | none
  let value ← s.cooked
  guard (value = s.raw)
  pure (value,← take [.rp,.semi] t)

def before (k : Initial) : Reader Literal := fun ts => do
  let (literal,t) ← claim [.word "f"] ts
  pure (literal,← AnnexProperty.verify (flags k) k.prior t)

def after (k : Initial) : Reader (Option Literal) := fun ts => do
  let (expected,t) ← if called k then do
      let (v,t) ← claim [.word "f",.lp,.rp] ts
      pure (some v,t)
    else pure (none,ts)
  pure (expected,← AnnexProperty.verify (flags k) false t)

structure Request where
  k : Initial
  prior : Text
  selected : Text
  finish : Text

def outer (ts : Tokens) : Option Request := do
  let (k,t) ← definition ts
  let (a,t) ← argument t
  let (b,t) ← argument t
  let (c,t) ← argument t
  guard t.isEmpty
  pure ⟨k,a,b,c⟩

def nested (ts : Tokens) : Option Program := do
  let input ← outer ts
  let expected ← textArgument (before input.k) [input.prior]
  let b ← textArgument AnnexEval.branch [input.selected]
  let last ← textArgument (after input.k) [input.finish]
  pure ⟨input.k,b,expected,last⟩

def direct (ts : Tokens) : Option Program := do
  let (expected,t) ← before .fresh ts
  let (b,t) ← AnnexEval.branch t
  guard t.isEmpty
  pure ⟨.fresh,b,expected,none⟩

def parse (ts : Tokens) : Option Program := do
  let t ← aliasVar ts
  match t with
  | ⟨.word "Object",_⟩::_ => nested t
  | _ => direct t

def HostScripts (t : Tokens) (p : Program) :=
  ∃ q, outer t = some q ∧ p.initial = q.k ∧ q.k.prior = true ∧
    Decoded (before p.initial) [q.prior] p.expected ∧
    Decoded AnnexEval.branch [q.selected] p.block ∧
    Decoded (after p.initial) [q.finish] p.last

def Straight (t : Tokens) (p : Program) :=
  p.initial = .fresh ∧ p.last = none ∧
  ∃ u, before .fresh t = some (p.expected,u) ∧ AnnexEval.branch u = some (p.block,[])

theorem defined {ts k t} (ok : definition ts = some (k,t)) : k.prior = true := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨⟨e,c⟩,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,kind,ok⟩ := unpack ok
  obtain ⟨_,_,eq⟩ := unpack ok
  cases eq
  cases e <;> cases c <;> cases kind <;> rfl

theorem prior {ts q} (ok : outer ts = some q) : q.k.prior = true := by
  obtain ⟨⟨_,_⟩,k,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,eq⟩ := unpack ok
  cases eq
  exact defined k

theorem scripts {ts p} (ok : nested ts = some p) : HostScripts ts p := by
  obtain ⟨_,input,ok⟩ := unpack ok
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,ok⟩ := unpack ok
  obtain ⟨_,c,eq⟩ := unpack ok
  cases eq
  exact ⟨_,input,rfl,prior input,text_sound a,text_sound b,text_sound c⟩

theorem straight {ts p} (ok : direct ts = some p) : Straight ts p := by
  obtain ⟨⟨_,_⟩,a,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,b,ok⟩ := unpack ok
  obtain ⟨_,stop,eq⟩ := unpack ok
  cases eq
  cases List.isEmpty_iff.mp (allowed stop)
  exact ⟨rfl,rfl,_,a,b⟩

theorem parsed {ts p} (ok : parse ts = some p) :
    ∃ t, aliasVar ts = some t ∧ (Straight t p ∨ HostScripts t p) := by
  obtain ⟨_,first,ok⟩ := unpack ok
  split at ok
  next => exact ⟨_,first,.inr (scripts ok)⟩
  next => exact ⟨_,first,.inl (straight ok)⟩

end JsProof.Test262.AnnexGlobal
