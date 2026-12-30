import Test262IntlRejectSite
import ObjectIntlTrials

/-!
All primitive rows are checked, including the empty string and strings
with embedded null or non-breaking-space units. Each row's rejection
uses a projected options heap independent of the immutable input array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (Site Getter)
open Intl.Options.Trials (Input materialized)

def vNull := Objects.Value.primitive .null

/-- The only locale forms allowed before the observed options check have
    no user hooks. The one accepted nonempty language tag is canonical en. -/
inductive ValidLocale : Locale → Prop where
  | omitted : ValidLocale .omitted
  | empty : Arrays.literal (some 7) [] = some (Arrays.build (some 7) 0 []) → ValidLocale .empty
  | en : Intl.Options.ascii "en" = [101,110] → ValidLocale .en

theorem locale (k : Locale) : ValidLocale k := by
  cases k with
  | omitted => exact .omitted
  | empty => exact .empty rfl
  | en => exact .en rfl

def Throws (site : Site) (v : V) := ∀ (ops : Assign.Ops Unit) (h : Store),
  site.prepare ops h v = some ⟨.typeError,h,[]⟩

def nonempty (vs : List V) := !vs.isEmpty && decide (vs.length ≤ Arrays.maxLength)
def CheckedInput (vs : List V) :=
  vs.isEmpty = false ∧ Input Symbols.Constant.iterator.id vs

theorem input {vs} (ok : nonempty vs = true) : CheckedInput vs := by
  rw [nonempty,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,materialized _ _ (of_decide_eq_true ok.2)⟩

def field (k : Key) : Getter := ⟨k,false,false⟩

def check (site : Site) : Batch → Bool
  | .nullArg => site.rejects vNull
  | .options vs => nonempty vs && vs.all site.rejects
  | .invalid k vs => nonempty vs && Intl.Options.Range.test site (field k) vs

def Fails (site : Site) : Batch → Prop
  | .nullArg => Throws site vNull
  | .options vs => CheckedInput vs ∧ ∀ v ∈ vs, Throws site v
  | .invalid k vs => CheckedInput vs ∧ Intl.Options.Range.Denied site (field k) vs

theorem rejected {site b} (ok : check site b = true) : Fails site b := by
  cases b with
  | nullArg => exact fun ops h => Site.denied (site:=site) (v:=vNull) ok ops h
  | options vs =>
    rw [check,Bool.and_eq_true,Values.checked_all] at ok
    exact ⟨input ok.1,fun v mem ops h => Site.denied (ok.2 v mem) ops h⟩
  | invalid k vs =>
    rw [check,Bool.and_eq_true] at ok
    exact ⟨input ok.1,Intl.Options.Range.denied ok.2⟩

def verify (p : Program) := available p.site && check p.site p.body
structure Passed (p : Program) : Prop where
  selected : Available p.site
  prior : ValidLocale p.kind
  fresh : ∀ w, Symbols.Constant.id w ≠ Symbols.firstFree
  observed : Fails p.site p.body

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨present ok.1,locale _,fun w => Symbols.fresh_distinct w _ (Nat.le_refl _),rejected ok.2⟩

end JsProof.Test262.IntlReject
