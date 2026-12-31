import ObjectIntlZoneCaseAll

/-!
The comparison uses only the leading published primary spellings
and one alias observed in the capability probe. No availability
condition on the rest can move that first failure.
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

def first := [
  "Africa/Abidjan","Africa/Algiers","Africa/Bissau",
  "Africa/Cairo","Africa/Casablanca","Africa/Ceuta",
  "Africa/El_Aaiun","Africa/Johannesburg","Africa/Juba",
  "Africa/Khartoum","Africa/Lagos","Africa/Maputo",
  "Africa/Monrovia","Africa/Nairobi","Africa/Ndjamena",
  "Africa/Sao_Tome","Africa/Tripoli","Africa/Tunis",
  "Africa/Windhoek","America/Adak","America/Anchorage",
  "America/Araguaina"].map ascii
def long := ascii "America/Argentina/Buenos_Aires"
def short := ascii "America/Buenos_Aires"
def leading := first ++ [long]

theorem count : first.length * 3 = 66 := by kernel_rfl
theorem distinctNames : store [] leading = leading := by kernel_rfl
theorem changes : long ≠ short := by decide +kernel

def Begins (input : List Text) := ∃ more, input = leading ++ more

theorem persists {input} (ok : Begins input) (xs : List Text) :
    ∃ rest, merged input xs = first ++ long::rest := by
  obtain ⟨tail,rfl⟩ := ok
  rw [merged,List.append_assoc]
  obtain ⟨t,eq⟩ := stable distinctNames (tail ++ xs)
  exact ⟨t,eq.trans (chain first long t)⟩

variable {xs : List Text}
structure Older (cat : Zones xs) : Prop where
  before : ∀ s ∈ first, (⟨s,s⟩ : Zone) ∈ cat.records
  alias : (⟨long,short⟩ : Zone) ∈ cat.records

inductive Until (cat : Zones xs) : List Text → Nat → Prop
  | stop {rest} :
      select .primary long cat.records = some short → long ≠ short →
      Until cat (long::rest) 0
  | next {s ss n} :
      select .primary s cat.records = some s →
      select .primary (uppercase s) cat.records = some s →
      select .primary (fold s) cat.records = some s →
      Until cat ss n → Until cat (s::ss) (3+n)

theorem untilAlias {cat : Zones xs} (host : Older cat) (rest) :
    Until cat (first ++ long::rest) 66 := by
  suffices pass : ∀ (ys : List Text), (∀ s ∈ ys, (⟨s,s⟩ : Zone) ∈ cat.records) →
      Until cat (ys ++ long::rest) (ys.length * 3) from pass first host.before
  intro ys seen
  induction ys with
  | nil => exact .stop (NamedZone.found host.alias rfl _) changes
  | cons s ss ih =>
    have hit := seen _ (.head _)
    rw [List.cons_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ 3]
    exact .next (NamedZone.found hit rfl _) (NamedZone.found hit (NamedZone.caps s) _)
      (NamedZone.found hit (NamedZone.twice s) _) (ih (fun x h => seen _ (.tail _ h)))

theorem failure {cat : Zones xs} (host : Older cat) {input} (ok : Begins input) :
    Until cat (merged input xs) 66 := by
  obtain ⟨tail,eq⟩ := persists ok xs
  rw [eq];exact untilAlias host tail

end JsProof.Objects.Intl.ZoneCase
