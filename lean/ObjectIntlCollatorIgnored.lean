import ObjectIntlCollatorRequested
import ObjectIntlTagOrderLiteral

/-!
Resolve only the projected Unicode request. ECMA-402 §10.2.3 rules
out all but co and the two optional keys. Changes to the types of
ignored keys during canonicalization are immaterial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorIgnored
open Values (Text)
open Options (ascii)
open CollatorKeys
open CollatorRequested (Base)
open Preference (Features)

structure Probe where
  key : Text
  value : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def Probe.tag (b : Base) (p : Probe) :=
  b.tag ++ (ascii "-u-" ++ (p.key ++ 45::p.value))

def words (s : Text) := (Language.parts s).1 :: (Language.parts s).2

def validType (s : Text) :=
  (words s).all fun w => decide (3 ≤ w.length ∧ w.length ≤ 8) && w.all Language.alphaNum

def off (key : Text) :=
  LocaleOptions.listed ["ka","kb","kc","kh","kk","kr","ks","vt"] key

def Probe.allowed (p : Probe) :=
  validType p.value &&
    if p.key = ascii "co" then LocaleOptions.listed ["invalid","search","standard"] p.value
    else off p.key

def Probe.request (p : Probe) : Option Text :=
  if p.key = ascii "co" then some p.value else none

structure Context where
  data : Data
  base : Base
  fields : Features
  punct : Bool
  best : data.best base.tag = base.tag
  invalid : (data.co .sort base.tag).supports (ascii "invalid") = false

def exampleContext (b : Base) (m : Features) (punct : Bool) : Context :=
  ⟨sample,b,m,punct,rfl,by cases b <;> rfl⟩

def Context.out (c : Context) (ext : Option Text) :=
  c.data.result .sort c.base.tag .co ext none

def Context.baseResult (c : Context) : Answer := ⟨c.base.tag,.string (ascii "default")⟩

theorem noExtension (c : Context) : c.out none = c.baseResult := by
  rw [Context.out,plain,c.best];rfl

theorem rejected (c : Context) {v} (miss : (c.data.co .sort c.base.tag).supports v = false) :
    c.out (some v) = c.out none := by
  unfold Context.out Data.result
  unfold Data.co at miss
  dsimp only
  rw [pick,Numeral.stage,miss];rfl

theorem noPreferred (c : Context) {v}
    (valid : LocaleOptions.listed ["invalid","search","standard"] v = true) :
    (c.data.co .sort c.base.tag).supports v = false := by
  simp only [LocaleOptions.listed,List.any_cons,List.any_nil,Bool.or_false,
    Bool.or_eq_true,decide_eq_true_eq] at valid
  rcases valid with rfl | rfl | rfl
  · exact c.invalid
  · exact c.data.search _ _
  · exact c.data.standard _ _

theorem dropped {p : Probe} (allow : p.allowed = true) (c : Context) :
    c.out p.request = c.out none := by
  rw [Probe.allowed,Bool.and_eq_true] at allow
  by_cases eq : p.key = ascii "co"
  · rw [Probe.request,ite_eq_left eq]
    have known := allow.2
    rw [ite_eq_left eq] at known
    exact rejected c (noPreferred c known)
  · rw [Probe.request,ite_eq_right eq]

end JsProof.Objects.Intl.CollatorIgnored
