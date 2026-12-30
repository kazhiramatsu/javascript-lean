import ObjectIntlLocaleLookup

/-!
ECMA-402 (2026) §§9.2.3, 9.2.4, 9.2.9, 15.5.10 and 15.5.12.
The later working draft uses a fixed root rather than DefaultLocale on a
collation miss. In the 2026 branch that row must be checked separately.
An absent BestFit result does not imply a failed prefix lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLookup
open Values (Text)
open Options (ascii)
open Filter (Choice)

def ArrayResult (xs : List Text) := ∀ (S : Type) (f : Arrays.Factory S) (h : Heap S),
  ∃ i t, Enumerate.create f h (LocaleNumerals.values xs) = some (i,t) ∧
    Enumerate.Created f h (LocaleNumerals.values xs) i t

theorem array_result {xs} (ok : List.length xs ≤ Arrays.maxLength) : ArrayResult xs :=
  fun _ _ _ => LocaleNumerals.dense ok _ _

def PrefixMiss (m : Match) (r : Request) :=
  ∀ tag ∈ r.prefixes, m.available tag = false

def Ordinary (r : Request) := r.keyword = .absent ∨
  (∃ s, r.keyword = .ca s) ∨ (∃ s, r.keyword = .nu s)

def NeedsDefault (d : Data) (r : Request) :=
  r.base.language ≠ "und" → (d.table d.defaultLocale).sorted = root

theorem collation_miss {d : Data} {r} (no : PrefixMiss d.collator r)
    (ordinary : Ordinary r) (h : NeedsDefault d r) (e : Edition) :
    d.co r e = root := by
  have miss := no_match.mpr no
  have plain : d.co r e = (d.selected r e).elim root (fun t => (d.table t).sorted) := by
    rw [Data.co]
    rcases ordinary with key | ⟨_,key⟩ | ⟨_,key⟩ <;> rw [key] <;> cases d.selected r e <;> rfl
  rw [plain]
  cases e with
  | draft => rw [Data.selected,miss]; rfl
  | published =>
    rw [Data.selected,miss]
    cases decEq r.base.language "und" with
    | isTrue yes => rw [ite_eq_left yes]; rfl
    | isFalse diff => rw [ite_eq_right diff]; exact h diff

theorem collation_keyword (d : Data) {r : Request} {v}
    (own : r.keyword = .co v) (e : Edition) :
    d.co r e = [ascii v] := by rw [Data.co,own]

theorem numeral_miss {d : Data} {r} (no : PrefixMiss d.number r)
    (bare : r.keyword = .absent) : d.nu r = [ascii "latn"] := by
  rw [Data.nu,bare,no_match.mpr no]; rfl

theorem numeral_keyword (d : Data) {r : Request} {v}
    (own : r.keyword = .nu v) : d.nu r = [ascii v] := by rw [Data.nu,own]

theorem direct_lookup {m : Match} {r} (no : PrefixMiss m r) :
    m.filtered r .lookup = [] := by
  rw [(filtered ..).2,lookup,no_match.mpr no]; rfl

theorem direct_best {m : Match} {r : Request} (no : m.best r.base.name = none) :
    m.filtered r .absent = [] := by
  rw [(filtered ..).2,fit,no]; rfl

theorem guarded_numbers {d : Data} {r : Request}
    (bare : r.keyword = .absent) (checked : d.number.filtered r .lookup = []) :
    d.nu r = [ascii "latn"] := by
  rw [(filtered ..).2,lookup] at checked
  cases found : d.number.lookup r with
  | none => exact numeral_miss (no_match.mp found) bare
  | some _ => rw [found] at checked; cases checked

/-- Sorting by UTF-16 units is idempotent on all returned collation lists.
This also covers empty lists and arbitrary ties allowed by the order. -/
theorem sorted (d : Data) (r : Request) (e : Edition) :
    let xs := d.co r e
    ArrayResult xs ∧ ArraySort.Stable (Info.rows 0 xs) (Info.rows 0 xs) ∧
    (∀ ys, ArraySort.Stable (Info.rows 0 xs) ys →
      ys.map ArraySort.Entry.value = xs.map Locales.text) := by
  obtain ⟨order,bound⟩ := ordered d r e
  exact ⟨array_result bound,Info.idempotent 0 order,fun _ => Info.sorted_copy order⟩

end JsProof.Objects.Intl.LocaleLookup
