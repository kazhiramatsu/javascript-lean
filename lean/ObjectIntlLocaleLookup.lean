import ObjectIntlLocaleDirection
import ObjectIntlFilterResult
import ObjectIntlLocaleNumerals

/-!
Restricted singleton locales with a language, optional script and optional
region. Unicode extensions are removed before lookup. There are no other
singleton subtags, variants or alias replacements in this input grammar.
The 2026 and later working draft branches of CollationsOfLocale differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLookup
open Values (Text)
open Options (ascii)
open LocaleDirection (Tag)
open Filter (Choice)

inductive Extension where
  | absent | co (value : String) | nu (value : String) | ca (value : String)
  deriving DecidableEq, Repr, Lean.ToExpr

def Extension.suffix : Extension → String
  | .absent => ""
  | .co v => "-u-co-" ++ v
  | .nu v => "-u-nu-" ++ v
  | .ca v => "-u-ca-" ++ v

structure Request where
  base : Tag
  keyword : Extension := .absent
  deriving DecidableEq, Repr, Lean.ToExpr

def Request.name (r : Request) := r.base.name ++ r.keyword.suffix
def Request.raw (r : Request) := ascii r.name

/-- Tag.accepted and LocaleDirection.prepared only use the complete raw spelling,
not the interpretation of its components. Keep those components in Request. -/
def Request.spelling (r : Request) : Tag := ⟨r.name,none,none⟩

def Request.prefixes (r : Request) :=
  let t := r.base
  let shorter := match t.writing with
    | some _ => [({t with region := none}).name,t.language]
    | none => [t.language]
  if t.region.isSome then t.name :: shorter else shorter

structure Match where
  available : String → Bool
  best : String → Option String

def Match.lookup (m : Match) (r : Request) := r.prefixes.find? m.available
def Match.choose (m : Match) (r : Request) (method : Text) :=
  if method = ascii "lookup" then m.lookup r else m.best r.base.name

def Match.filtered (m : Match) (r : Request) (mode : Choice) :=
  Filter.filter (fun method tag => decide (tag = r.raw) && (m.choose r method).isSome)
    mode.name [r.raw]

theorem no_match {m : Match} {r} : m.lookup r = none ↔
    ∀ tag ∈ r.prefixes, m.available tag = false := by
  unfold Match.lookup
  generalize Request.prefixes r = xs
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.find?_cons]
    cases a : m.available x with
    | true =>
      constructor
      · intro h; cases h
      · intro h
        rw [h _ (.head _)] at a
        cases a
    | false =>
      refine ⟨fun h tag hit => ?_,fun h => ih.mpr (fun _ hit => h _ (.tail _ hit))⟩
      cases hit with
      | head => exact a
      | tail _ tail => exact ih.mp h tag tail

theorem filtered (m : Match) (r : Request) (c : Choice) :
    Filter.method c.property = some c.name ∧
    m.filtered r c = if (m.choose r c.name).isSome then [r.raw] else [] := by
  refine ⟨c.chosen,?_⟩
  rw [Match.filtered,Filter.filter,List.filter_cons,decide_eq_true (rfl : r.raw = _)]
  cases m.choose r c.name <;> rfl

theorem lookup (m : Match) (r : Request) : m.choose r Choice.lookup.name = m.lookup r :=
  ite_eq_left rfl

theorem fit (m : Match) (r : Request) : m.choose r Choice.absent.name = m.best r.base.name :=
  ite_eq_right (by decide)

structure Row where
  /-- Values after removing the initial null in [[co]]. -/
  raw : List Text
  sorted : List Text
  permutation : sorted.Perm raw
  ordered : Info.Alphabetical sorted
  small : sorted.length ≤ Arrays.maxLength
  reserved : ∀ x ∈ raw, x ≠ ascii "standard" ∧ x ≠ ascii "search"

def root := [ascii "emoji",ascii "eor"]

theorem root_order : Info.Alphabetical root := by
  refine .cons ?_ (.cons ?_ .nil)
  · intro x h
    rw [List.mem_singleton] at h
    rw [h]
    rfl
  · intro x h; cases h

structure Data where
  collator : Match
  number : Match
  defaultLocale : String
  table : String → Row
  first : String → Text

inductive Edition where | published | draft
  deriving Repr, DecidableEq, Lean.ToExpr

def Data.selected (d : Data) (r : Request) : Edition → Option String
  | .published =>
    if r.base.language = "und" then none
    else some ((d.collator.lookup r).getD d.defaultLocale)
  | .draft => d.collator.lookup r

def Data.co (d : Data) (r : Request) (edition : Edition) :=
  match r.keyword with
  | .co s => [ascii s]
  | _ =>
    match d.selected r edition with
    | none => root
    | some tag => (d.table tag).sorted

def Data.nu (d : Data) (r : Request) :=
  match r.keyword with
  | .nu s => [ascii s]
  | _ => [((d.number.lookup r).map d.first).getD (ascii "latn")]

theorem numbers (d : Data) (r : Request) : (d.nu r).length = 1 := by
  rw [Data.nu]; cases r.keyword <;> rfl

theorem ordered (d : Data) (r : Request) (e : Edition) :
    Info.Alphabetical (d.co r e) ∧ (d.co r e).length ≤ Arrays.maxLength := by
  rw [Data.co]
  cases r.keyword with
  | co _ => exact ⟨.cons (fun _ h => by cases h) .nil,show 1 ≤ Arrays.maxLength by decide⟩
  | _ =>
    cases d.selected r e with
    | none => exact ⟨root_order,show 2 ≤ Arrays.maxLength by decide⟩
    | some t => exact ⟨(d.table t).ordered,(d.table t).small⟩

theorem default_split {d : Data} {r} (no : d.collator.lookup r = none)
    (ordinary : r.base.language ≠ "und") (bare : r.keyword = .absent) :
    d.co r .published = (d.table d.defaultLocale).sorted ∧ d.co r .draft = root := by
  rw [Data.co,Data.co,bare,Data.selected,Data.selected,ite_eq_right ordinary,no]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.LocaleLookup
