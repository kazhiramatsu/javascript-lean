import ObjectIntlSystemDigitsSeries
import ObjectIntlResultEnumerable

/-!
Produce a concrete witness for every harness and locale hypothesis.
The construction does not postulate any mapping from the helper to an output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Text)
open Locales (text)

theorem available : Catalogue.digits.all (Catalogue.wellFormed .numerals) = true :=
  by kernel_rfl

def language : Locale Catalogue.digits :=
  ⟨Options.ascii "en-US",
    ⟨by intro eq; contradiction,
     (Values.checked_all _ _).mp available,by decide,
     fun no => by contradiction,fun _ _ hit => hit⟩,
    ⟨⟨Options.ascii "latn",fun s => Catalogue.supported s Catalogue.digits,by kernel_rfl⟩,
      fun _ => rfl⟩,fun _ => [],fun _ => []⟩

theorem ordinary : language.Plain := fun _ _ => ⟨rfl,rfl⟩

theorem validNames : ResultTable.allowed Catalogue.digits = true := by kernel_rfl

def find (k : Text) : List Entry → Value
  | [] => .undef
  | r::rs => if r.key = k then text r.alphabet.source else find k rs

theorem found {rs : List Entry} (one : (rs.map Entry.key).Nodup)
    {r : Entry} (mem : r ∈ rs) : find r.key rs = text r.alphabet.source := by
  induction rs with
  | nil => cases mem
  | cons s rs ih =>
    cases List.mem_cons.mp mem with
    | inl eq => rw [eq,find,ite_eq_left rfl]
    | inr tail =>
      have distinct := List.nodup_cons.mp one
      have inside : r.key ∈ rs.map Entry.key := by
        have lift {ys : List Entry} (h : r ∈ ys) : r.key ∈ ys.map Entry.key := by
          induction ys with
          | nil => cases h
          | cons y ys more =>
            cases h with
            | head => exact .head _
            | tail _ step => exact .tail _ (more step)
        exact lift tail
      have ne : s.key ≠ r.key := fun eq => distinct.1 (eq.symm ▸ inside)
      rw [find,ite_eq_right ne,ih distinct.2 tail]

def data := ResultTable.result (fun k => find k table) Catalogue.digits
def heap : Heap Payload := ⟨[{},BindPair.parent,BindPair.proto,data],{}⟩

theorem origin : EntryPairs.Origin heap 3 (table.map row) := by
  have good := ResultTable.admitted validNames
  have unique : (table.map Entry.key).Nodup := keys.symm ▸ good.unique
  refine ⟨⟨rfl,rfl,rfl⟩,by rw [List.length_map,count]; decide,data,rfl,good.keys _,?_⟩
  intro x hit
  have fromRow {rs : List Entry} (inside : x ∈ rs.map row) :
      ∃ r ∈ rs, x = row r := by
    induction rs with
    | nil => cases inside
    | cons r rs ih =>
      cases inside with
      | head => exact ⟨r,.head _,rfl⟩
      | tail _ step =>
        obtain ⟨s,tail,eq⟩ := ih step
        exact ⟨s,.tail _ tail,eq⟩
  obtain ⟨r,mem,rfl⟩ := fromRow hit
  have access := ResultTable.own (key mem) (fun k => find k table)
  rw [found unique mem] at access
  exact access

end JsProof.Objects.Intl.SystemDigits
