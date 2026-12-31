import ObjectIntlZoneCaseCalls

/-!
Given a supportedValuesOf inventory and the complete lexical table,
the normative result covers all cases of the union. Repeated names
are visited once. Any additional reported primary zones are included
without fixing their number or order in the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneCase
open Values (Text)
open Locales (text)
open Options (ascii)
open Catalogue (Zone Zones)
open NamedZone (Edition select fold uppercase)

variable {xs : List Text}

structure Exercised (cat : Zones xs) (input : List Text) : Prop where
  published : ∀ p h, Canonical.Created (S:=Unit) p h xs
  spread : ∀ p h, Canonical.Created (S:=Unit) p h (input++xs)
  insertions : ∀ reg key, Catalogue.Adds reg key [] (input++xs) (table (merged input xs))
  iterator : Keyed.Visits (table (merged input xs)) (.openAt 0) ((merged input xs).map entry)
  retained : ∀ p h, Canonical.Created (S:=Unit) p h (merged input xs)
  unique : (merged input xs).Nodup
  exactly : ∀ k, k ∈ merged input xs ↔ k ∈ input ∨ k ∈ xs
  visits : Checks cat (merged input xs)

theorem exactly (k input xs) : k ∈ merged input xs ↔ k ∈ input ∨ k ∈ xs := by
  rw [merged,members,List.mem_append]
  exact ⟨fun ok => by rcases ok with no|yes;cases no;exact yes,fun ok => .inr ok⟩

theorem all {cat : Zones xs} {input : List Text}
    (conditions : Conditions cat input) (known : ∀ x ∈ input, suitable x = true) :
    Exercised cat input := by
  have bound := conditions.fits
  rw [List.length_append] at bound
  have pub := Nat.le_trans (Nat.le_add_left ..) bound
  refine ⟨fun p h => Canonical.created p h pub,fun p h => Canonical.created p h conditions.fits,
    fun reg key => adds reg key [] _,order _,fun p h => Canonical.created p h (merged_bound conditions.fits),
    distinct .nil,fun k => exactly k _ _,checks ?_⟩
  intro s mem
  rcases (exactly s input xs).mp mem with literal|extra
  · exact checked (known s literal) (conditions.known s literal)
  · exact checked (conditions.extra s extra) ⟨s,cat.published s extra⟩

end JsProof.Objects.Intl.ZoneCase
