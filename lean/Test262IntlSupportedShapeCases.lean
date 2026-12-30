import ObjectIntlSupportedProbe
import ObjectIntlSupportedCompare

/-!
Stable normalization and singleton support are conditions on the
locale data. English has a concrete canonicalization proof. The
additional locale list uses independent singleton canonicalization
facts for the (possibly unsupported by this reader) language spellings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedShape
open Values Objects


open Intl
open Intl.SupportedAll (tag done result Answer Same IndexProbe LengthProbe Positive temporary)
open Intl.Filter (Choice Match noArguments)
open Intl.ResolvedRequest (Normalize)
open Intl.Canonical (Tags canonical)
open Intl.Locales (text)

structure Operations : Prop where
  checked : ∀ m, Positive m .absent [tag] →
    Answer noArguments canonical m .absent [tag]
  string : ∀ call ops, Intl.Canonical.collectInput (Intl.Canonical.plain call ops 5 2)
    noArguments (text tag) = some (.normal [tag],temporary noArguments [tag])
  first : IndexProbe
  second : LengthProbe

theorem operations : Operations := by
  refine ⟨?_,fun call ops => Intl.Canonical.one call ops rfl,SupportedAll.index,
    SupportedAll.length⟩
  intro m positive
  have r : SupportedAll.Request [tag] := by
    refine ⟨(by decide : 1 ≤ Arrays.maxLength),(by decide : [tag].Nodup),?_⟩
    intro t mem
    cases List.mem_singleton.mp mem
    rfl
  apply SupportedAll.answer _ r
  refine ⟨?_,positive⟩
  intro t mem
  cases List.mem_singleton.mp mem
  rfl

def legal (xs : Tags) := decide (xs.length ≤ Arrays.maxLength) && decide xs.Nodup &&
  xs.all (fun t => Strings.allowed t && !Intl.Language.rejected t)

theorem request {xs} (ok : legal xs = true) : SupportedAll.Request xs := by
  rw [legal,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro t mem
  exact (Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp ok.2 t mem)).1

def Comparison (c : Choice) (xs : Tags) :=
  SupportedAll.Request xs ∧
    ∀ f m, SupportedAll.Data f m c xs → ∀ h,
      Answer h f m c xs ∧ Same (temporary (result h c xs) xs) (done h c xs).nodes.length
        (result h c xs).nodes.length xs ∧
      Same (result h c xs) (done h c xs).nodes.length h.nodes.length xs

theorem compared (c : Choice) {xs : Tags} (ok : legal xs = true) : Comparison c xs := by
  have r := request ok
  refine ⟨r,?_⟩
  intro f m conditions h
  have actual := SupportedAll.answer h r conditions
  exact ⟨actual,SupportedAll.literal r.small actual,SupportedAll.original r.small actual⟩

end JsProof.Test262.IntlSupportedShape
