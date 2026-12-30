import Test262ShadowSymbolRegistry

/-!
Check the source's creation and registration arguments in their own
realms. The observation proof applies even when the private description
and shared registry key happen to be identical.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowSymbol
open JsProof.Values
open GlobalVisibility (ascii)
open Symbols (Pool Earlier next keyFor intern)
open SymbolPrototype (protoId wrapper wrapperId initial prototype withBox Member)
open PrimitiveHome (address key)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowCall (declaration expected)
open ShadowWrap (evaluation)
open ShadowEval (literal)

abbrev lex := ShadowEval.lex

structure Program where
  functionType : Text
  description : Text
  innerKey : Text
  outerKey : Text
  observed : List Datum
  deriving Repr, Lean.ToExpr

def Expected (enabled : Bool) (p : Program) :=
  enabled = true ∧ p.functionType = ascii "function" ∧ p.innerKey = p.outerKey ∧
    p.observed = [.text (ascii "symbol"),.text (SymbolPrototype.descriptive (some p.description)),
      .text p.innerKey,.undef,.text p.description]

instance (b : Bool) (p : Program) : Decidable (Expected b p) := by
  unfold Expected;infer_instance

def approved (enabled : Bool) (p : Program) := decide (Expected enabled p)

def Observed (enabled : Bool) (p : Program) :=
  Expected enabled p ∧ ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
    ∀ prior, Earlier prior → Evidence prior p.description p.innerKey

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,ShadowBase.created _,fun _ ok => every_registry ok _ _⟩,fun h => h.1⟩

def constructorCall (reg : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "Symbol"] ts
  let t ← if reg then take [.dot,.word "for"] t else some t
  let (s,t) ← string (← take [.lp] t)
  return (s,← take [.rp] t)

def keyRead (name : String) (ts : Tokens) :=
  expected [.word "Symbol",.dot,.word "keyFor",.lp,.word name,.rp] ts

def statement : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "assert",true⟩::t => some (⟨.word "assert",true⟩::t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← ShadowGate.init .evaluate ts
  let (body,t) ← declaration "s" (← take ShadowGate.setupRealm t)
  let (d,[]) ← constructorCall false body | none
  let (ty,t) ← expected [.word "typeof",.word "s"] (← take [.semi] t)
  let t ← GlobalPrimitive.start [.word "s",.dot,.word "constructor"] t
  let t ← message (← take [.word "Symbol"] t)
  let t ← GlobalPrimitive.start [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "s",.rp] t
  let t ← take [.word "Symbol",.dot,.word "prototype",.rp,.semi] t
  let (showing,t) ← expected [.word "Symbol",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp,.word "s",.rp] t
  let (body,t) ← declaration "shadowX" t
  let (shadow,[]) ← constructorCall true body | none
  let (localKey,t) ← constructorCall true (← take [.semi,.word "const",.word "myX",.eq] t)
  let t ← GlobalPrimitive.start [.word "shadowX"] (← statement t)
  let t ← message (← take [.word "myX"] t)
  let (registered,t) ← keyRead "shadowX" t
  let (privateKey,t) ← keyRead "s" t
  let t ← take [.word "const",.lc,.word "get",.colon,.word "description",.rc,
    .eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "Symbol",.dot,
    .word "prototype",.comma,.str (ascii "description"),.rp,.semi] t
  let (shown,[]) ← expected [.word "description",.dot,.word "call",.lp,.word "s",.rp] t | none
  return ⟨kind,d,shadow,localKey,[ty,showing,registered,privateKey,shown]⟩

def Pass (helper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed helper p

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.ShadowSymbol
