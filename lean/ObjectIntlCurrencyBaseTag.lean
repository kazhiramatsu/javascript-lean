import ObjectIntlPrototypeTaintLanguage
import ObjectIntlNumeral

/-!
testIntl.js getLocaleBaseName on the admitted default locales. Attached Unicode currency preferences are well-formed but not a relevant key for NumberFormat. ResolveLocale retains only a numbering-system preference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CurrencyBase
open Values (Text)
open Options (ascii)
open Language (parts region script skip)
open Numeral (Catalog resolve)

def extension := ascii "u-cu-krw"
def suffix := [ascii "u",ascii "cu",ascii "krw"]
def tag (s : Text) (full : Bool) := if full then s ++ 45 :: extension else s

theorem split (s : Text) :
    parts (tag s true) = ((parts s).1,(parts s).2 ++ suffix) := by
  change parts (s ++ 45 :: extension) = _
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,parts,ih,parts]
    cases parts cs
    dsimp only
    split <;> rfl

def shortTail : List Text → Bool
  | [] => true
  | [r] => region r && decide (r.length = 2)
  | _ => false

def accepts (s : Text) := PrototypeTaint.accepted s && shortTail (parts s).2
def singleton (rs : List Text) := rs.any (fun w => decide (w.length = 1))

def getLocaleBaseName (s : Text) : Option Text :=
  if singleton (parts s).2 then none else some s

theorem base {s} (ok : shortTail (parts s).2 = true) : getLocaleBaseName s = some s := by
  rw [getLocaleBaseName]
  unfold shortTail at ok
  split at ok
  next h => rw [h];rfl
  next r h =>
    have two := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
    rw [h,singleton,List.any_cons,two];rfl
  next => cases ok

theorem consume {rs} (ok : shortTail rs = true) (extra : List Text)
    (none : skip region (skip script extra) = extra) :
    skip region (skip script (rs ++ extra)) = extra := by
  cases rs with
  | nil => exact none
  | cons r rest =>
    cases rest with
    | cons => cases ok
    | nil =>
      change (region r && decide (r.length = 2)) = true at ok
      obtain ⟨valid,len⟩ := (Bool.and_eq_true _ _).mp ok
      have two := of_decide_eq_true len
      have no : script r = false := by rw [script,two];rfl
      rw [List.cons_append,List.nil_append,skip,ite_eq_right (by rw [no];decide),
        skip,ite_eq_left valid]

def prefs (full : Bool) : List (Text × Text) :=
  if full then [(ascii "cu",ascii "krw")] else []

def system (full : Bool) := ((prefs full).find? (fun e => decide (e.1 = ascii "nu"))).map Prod.snd

structure Accepted (s : Text) : Prop where
  original : PrototypeTaint.Default s
  result : getLocaleBaseName s = some s
  primary : (parts (tag s true)).1 = (parts s).1
  exactly : skip region (skip script (parts (tag s true)).2) = suffix
  valid : Language.Necessary (tag s true)
  ignored : ∀ (d : Catalog) full, system full = none ∧
    resolve d ⟨s,system full,none⟩ = ⟨s,d.defaultSystem⟩

theorem accepted {s} (ok : accepts s = true) : Accepted s := by
  rw [accepts,Bool.and_eq_true] at ok
  have tagOk := PrototypeTaint.recognized ok.1
  have language : (parts (tag s true)).1 = (parts s).1 := by rw [split]
  have endTag : skip region (skip script (parts (tag s true)).2) = suffix := by
    rw [split]
    exact consume ok.2 _ rfl
  refine ⟨tagOk,base ok.2,language,endTag,⟨?_,?_⟩,?_⟩
  · rw [language];exact tagOk.canonical.primary
  · rw [endTag]
    exact .ext rfl (w:=[117]) rfl (by decide) rfl
      (.body rfl rfl (.body rfl rfl (.done rfl)))
  · intro d full
    cases full <;> exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.CurrencyBase
