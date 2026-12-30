import ObjectIntlCaseList
import Test262IntlCase
import Test262Reflexivity

/-!
The receiver is a string primitive. It resolves and converts normally.
Only a proved malformed second language tag may produce RangeError.
The proof works for every possible transformation continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseList
open Values Objects


open Strings.Casing (Direction)
open Intl.Locales (text)
open Intl.Canonical (canonical collect plain collectInput)
open ArrayCallback.Dense (buffer)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlCase.lexAll

structure Program where
  first : Text
  second : Text
  input : Text
  direction : Direction
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← IntlNumeral.Read.text (← take [.word "var",.word "locales",.eq,.lb] ts)
  let (b,t) ← IntlNumeral.Read.text (← take [.comma] t)
  let (s,t) ← IntlNumeral.Read.text (← take [.comma,.rb,.semi,.word "assert",.dot,.word "throws",
    .lp,.word "RangeError",.comma,.word "function",.lp,.rp,.lc] t)
  let ⟨.dot,_⟩::⟨.word method,_⟩::rest := t | none
  let d ← StringLocale.direction method
  let [] ← take [.lp,.word "locales",.rp,.semi,.rc,.rp,.semi] rest | none
  return ⟨a,b,s,d⟩

def verify (p : Program) := Strings.allowed p.input &&
  decide (canonical p.first = some p.first) && Intl.Locales.malformed p.second

def Program.args (p : Program) := Intl.CaseList.values [p.first] p.second []

structure Passed (p : Program) : Prop where
  method : StringLocale.Listed p.direction
  lookup : StringMethodLoan.Resolved (StringLocale.site p.direction) StringLocale.initial
    (text p.input) StringLocale.initial
  converted : ∀ {S : Type} (o : Strings.Ops S) (h : Heap S),
    Strings.Coerced o h (text p.input) .string o.codec.asText (.normal p.input,h)
  valid : Intl.Canonical.Admitted p.first p.first
  malformed : Intl.Locales.Invalid p.second
  literal : ∀ proto, Arrays.literal proto (p.args.map some) = some (buffer proto p.args)
  blocked : ∀ {S : Type} (call : Calls S) (strings : Strings.Ops S) (a r : Nat)
    (h : Heap S) proto (i : Nat), h.node i = some (buffer proto p.args) →
    ∀ (later : Intl.Canonical.Tags → Heap S → Option (Outcome S Objects.Value)),
      Outcome.after (collectInput (plain call strings a r) h (.object i)) later =
        some (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some r}).2)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨good,first⟩,second⟩ := ok
  refine ⟨StringLocale.listed _,IntlCase.resolved _ _,?_,Intl.Canonical.accepted first,
    Intl.Locales.invalid second,fun _ => rfl,?_⟩
  · intro S o h
    apply Strings.Coerced.value (Conversion.Exotic.run_iff.mp (by rfl))
    change (if Strings.allowed p.input then some (Completion.normal p.input) else none) = _
    exact ite_eq_left good
  · intro S call strings a r h proto i node later
    have success : collect [] [p.first] = some [p.first] := by
      rw [collect,first];rfl
    exact Intl.CaseList.early call strings node (show 2 ≤ Arrays.maxLength by decide) success second later


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCaseList
