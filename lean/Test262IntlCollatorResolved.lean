import Test262IntlCollatorResolvedRead
import Test262IntlCollatorResolvedRealm
import Test262Reflexivity
import Test262Source

/-!
Bind both construction traces and every live descriptor probe to the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorResolved
open Values Objects


open Intl.Options (ascii)
open Intl.CollatorResolved

def verify (p : Program) := decide (p.usage = ascii "sort" ∧
  p.sensitivity = ascii "variant" ∧ p.punctuation = false ∧
  p.properties = mandatory.map (fun k => ascii k.name))

structure Passed (p : Program) : Prop where
  descriptorOrder : p.properties = mandatory.map (fun k => ascii k.name)
  matching : ∀ m s, Intl.PrototypeTaint.resolve m false s [] = s
  collation : ∀ (s : Defaults) m d, Matches s m d →
    d.result .sort s.locale .co none none = ⟨s.locale,.string (ascii "default")⟩
  success : ∀ (s b : Defaults), Intl.PrototypeTaint.accepted s.locale = true →
    s.punctuation = false → Content s ∧ Pair s b ∧
      Row.usage.read s = some (Intl.Locales.text p.usage) ∧
      Row.sensitivity.read s = some (Intl.Locales.text p.sensitivity) ∧
      Row.punctuation.read s = some (Intl.Preference.flag p.punctuation)

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨usage,sensitivity,punct,order⟩ := of_decide_eq_true ok
  refine ⟨order,fun _ _ => Intl.PrototypeTaint.emptyResolution _ _ _,
    fun _ _ _ data => (resolved data).1,?_⟩
  intro s b locale setting
  have facts := contents locale setting
  rw [usage,sensitivity,punct]
  exact ⟨facts,pair facts.canonical b,rfl,rfl,facts.punctuation⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCollatorResolved
