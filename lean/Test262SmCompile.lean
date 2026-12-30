import Test262SmCompileEffects

/-!
Read the whole declaration, validated descriptor method, dynamic constructor expression, the single argument and both assertions. The first unit of the cooked body must be U+0040. Unsupported bodies carry no certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCompile
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

structure Program where
  kind : Kind
  body : Text
  expected : Bool
  deriving Repr, Lean.ToExpr

namespace Decode

def init : List Lexeme :=
  [.word "var",.word "getProtoCalled",.eq,.word "false",.semi,
   .word "var",.word "newTarget",.eq,.word "Object",.dot,.word "defineProperty",.lp,
   .word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.rp,.comma,
   .str (ascii "prototype"),.comma,.lc,.word "get",.lp,.rp,.lc,
   .word "getProtoCalled",.eq,.word "true",.semi,.word "return"]

def constructor (ts : Tokens) : Option (Kind × Tokens) := do
  if let some t := take [.word "var",.word "Generator",.eq,.word "function",.star] ts then
    return (.generator,← take [.lp,.rp,.lc,.rc,.dot,.word "constructor",.semi] t)
  if let some t := take [.word "var",.word "AsyncGenerator",.eq,.word "async"] ts then
    return (.asyncGenerator,← take [.word "function",.star,.lp,.rp,.lc,.rc,.dot,
      .word "constructor",.semi] (← tight t))
  if let some t := take [.word "var",.word "AsyncFunction",.eq,.word "async"] ts then
    return (.asyncFunction,← take [.word "function",.lp,.rp,.lc,.rc,.dot,
      .word "constructor",.semi] (← tight t))
  pure (.ordinary,ts)

end Decode

def parse (ts : Tokens) : Option Program := do
  let t ← tight (← take Decode.init ts)
  let (kind,t) ← Decode.constructor (← take [.word "null",.semi,.rc,.rc,.rp,.semi] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] t
  let (s,t) ← textToken (← take [.arrow,.lc,.word "Reflect",.dot,.word "construct",.lp,
    .word kind.binding,.comma,.lb] (← tight t))
  let ⟨.word want,_⟩::t ← take [.rb,.comma,.word "newTarget",.rp,.semi,.rc,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "getProtoCalled",.comma] t | none
  guard (want == "false" || want == "true")
  let [] ← take [.rp,.semi] t | none
  pure ⟨kind,s,want == "true"⟩

def approved (p : Program) :=
  decide (p.body.head? = some 64) && decide (p.expected = false)

def Runs (p : Program) :=
  let f := p.kind
  let s := p.body
  Witness f s p.expected ∧
  JsProof.Objects.Properties.defineProperty .object hooks (raw f s) 2 (.object bound)
    (key "prototype") (.object attributes) = some (.normal (.object bound),defined f s) ∧
  (∀ strict, fetch strict f.binding (ready f s) = some (.object ctor) ∧
    fetch strict "newTarget" (ready f s) = some (.object bound) ∧
    fetch strict "getProtoCalled" (ready f s) = some (flag false)) ∧
  FunctionDispatch.Effects.Collected ops (ready f s) args 1 [bodyValue s] (ready f s) ∧
  (∀ resume, reflect true f [] resume =
    (resume (mark (ready f [])) f (.primitive .null)).map project)

theorem approved_iff : approved p = true ↔ Runs p := by
  obtain ⟨f,s,b⟩ := p
  constructor
  · intro ok
    rw [approved,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨start,no⟩ := ok
    change s.head? = some 64 at start
    cases s with
    | nil => cases start
    | cons u tail =>
      cases start
      exact ⟨witness_iff.mpr ⟨⟨_,rfl⟩,no⟩,(setup _ _).2.2.1,
        fun strict => (resolves _ _ strict).2.2,(list _ _).2,valid_reads _⟩
  · rintro ⟨witness,_⟩
    change Witness f s b at witness
    obtain ⟨⟨_,rfl⟩,rfl⟩ := witness_iff.mp witness
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmCompile
