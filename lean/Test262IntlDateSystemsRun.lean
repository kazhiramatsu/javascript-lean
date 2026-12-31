import Test262IntlDateSystemsRead

/-!
Prove the probes for independent support catalogs. Calendar
and numbering assertions remain distinct even if a filter or a
particular conflict pair would be skipped on this host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateSystems
open Values (Text Number)
open Objects


open Intl.DateSystems
open Intl.Options (ascii)
open Intl.CollatorRequested (Base)
open Intl.Numeral (Catalog)

open IntlSystemChoice (Guarded)

def agrees (x : Guarded) (k : Intl.DateSystems.Kind) :=
  decide (x.guardValue = k.name) && decide (x.suffix = k.suffix) && decide (x.expected = k.name)

def verify (usesIncludes : Bool) : Program → Bool
  | .casing a b c d => usesIncludes &&
    IntlSystemChoice.agrees a .latin && IntlSystemChoice.agrees b .arabic &&
    agrees c .gregory && agrees d .chinese
  | .options => !usesIncludes

structure Reached (r : Guarded) (k : Intl.DateSystems.Kind) : Prop where
  tested : r.guardValue = k.name
  actual : r.suffix = k.suffix
  selected : ∀ b d, Casing b d k ∧
    (includes d k = true →
      Intl.Language.parts (b.tag ++ r.suffix) = pieces b k ∧ Trial b d (some k.name) none r.expected)

theorem reached {r k} (ok : agrees r k = true) : Reached r k := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,fun b d => ⟨casing b d k,?_⟩⟩
  rw [ok.1.2,ok.2]
  exact (casing b d k).inside

structure Passed (usesIncludes : Bool) (p : Program) : Prop where
  both : ∀ b nu ca, Intl.SystemChoice.Discovery b nu ∧ Discovery b ca
  active : ∀ b nu ca, Full nu ca →
    Intl.SystemChoice.supports nu b = [ascii "latn",ascii "arab"] ∧
    supports ca b = [ascii "gregory",ascii "chinese"] ∧
    Intl.SystemChoice.lastOther (Intl.SystemChoice.names nu) (ascii "arab") = some (ascii "latn") ∧
    Intl.SystemChoice.lastOther (Intl.SystemChoice.names nu) (ascii "latn") = some (ascii "arab") ∧
    Intl.SystemChoice.lastOther (names ca) (ascii "gregory") = some (ascii "chinese") ∧
    Intl.SystemChoice.lastOther (names ca) (ascii "chinese") = some (ascii "gregory")
  tested : match p with
    | .casing x y z w => usesIncludes = true ∧
      IntlSystemChoice.Reached x .latin ∧ IntlSystemChoice.Reached y .arabic ∧
      Reached z .gregory ∧ Reached w .chinese
    | .options => usesIncludes = false ∧
      ∀ b nu ca, Intl.SystemChoice.Matrix b nu ∧ Matrix b ca

theorem verified {usesIncludes p} (ok : verify usesIncludes p = true) :
    Passed usesIncludes p := by
  refine ⟨fun _ _ _ => ⟨Intl.SystemChoice.discoveryProof _ _,Intl.DateSystems.discovery _ _⟩,
    fun b _ _ h => conflicts b h,?_⟩
  cases p with
  | casing x y z w =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨ok.1.1.1.1,IntlSystemChoice.reached ok.1.1.1.2,IntlSystemChoice.reached ok.1.1.2,
      reached ok.1.2,reached ok.2⟩
  | options =>
    rw [verify,Bool.not_eq_true'] at ok
    exact ⟨ok,fun _ _ _ => ⟨Intl.SystemChoice.matrix _ _,Intl.DateSystems.matrix _ _⟩⟩

end JsProof.Test262.IntlDateSystems
