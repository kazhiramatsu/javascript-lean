import Test262IntlLocaleInfoSyntax

/-!
Define the observational semantics rather than fixing test
answers. In particular, no region means an undefined result and a
region with no zones gives the empty array. These are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleInfo
open Values Objects


open Intl.Info (Data Tag Constructed Cycle)
open ArraySort (Entry Stable)

def Selected (t : Tag) := ∀ {S : Type} p (h : Heap S), Constructed t p h
def Produced (xs : List Text) := ∀ {S : Type} p (h : Heap S), Intl.Canonical.Created p h xs

def SortedCopy (xs : List Text) :=
  ∀ ys : List Entry, Stable (Intl.Info.rows 0 xs) ys →
    ys.map Entry.value = xs.map Intl.Locales.text

def Collations (d : Data) (t : Tag) (kind : Loop) : Prop :=
  Selected t ∧ Produced (d.collations t) ∧
  match kind with
  | .array => True
  | .sorted => SortedCopy (d.collations t)
  | .permitted => (d.collations t).length ≠ 0 ∧
    ∀ s ∈ d.collations t, s ≠ Intl.Options.ascii "standard" ∧ s ≠ Intl.Options.ascii "search"

def Assumption (d : Data) (site : Profile) (p : Program) : Prop :=
  match site,p with
  | .nonempty,.zones _ => d.zones (Intl.Options.ascii "US") ≠ []
  | .nonempty,.collations .permitted ts => ∀ t ∈ ts, d.collations t ≠ []
  | _,_ => True

def Observation (d : Data) : Program → Prop
  | .calendars t => Selected t ∧ Produced (d.calendar t) ∧ 0 < (d.calendar t).length
  | .cycles t => Selected t ∧ Produced (d.hourCycle t)
  | .cycleList t choices => Selected t ∧ Produced (d.hourCycle t) ∧
      0 < (d.hourCycle t).length ∧ ∀ x ∈ d.hourCycle t, x ∈ choices
  | .zones t => Selected t ∧ ∃ xs, d.timeZones t = some xs ∧ Produced xs ∧ 0 < xs.length
  | .noZones t => Selected t ∧ d.timeZones t = none
  | .sortedZones t => Selected t ∧ ∃ xs, d.timeZones t = some xs ∧ Produced xs ∧ SortedCopy xs
  | .text t => Selected t ∧ ∀ {S : Type} (h : Heap S) p, Intl.Info.TextResult h p (d.rtl t)
  | .week t => Selected t ∧ ∀ {S : Type} (h : Heap S) p a, Intl.Info.WeekResult h p a (d.week t)
  | .numbering t count => Selected t ∧ Produced (d.numeral t) ∧ (d.numeral t).length = count
  | .collations kind ts => ts ≠ [] ∧ ∀ t ∈ ts, Collations d t kind

def Passed (site : Profile) (p : Program) :=
  ∀ d : Data, Assumption d site p → Observation d p

def admits (xs : List Text) (c : Cycle) :=
  xs.any fun x => decide (x = c.code)

def verify (site : Profile) : Program → Bool
  | .calendars _ | .cycles _ | .text _ | .week _ => decide (site = .shape)
  | .cycleList _ xs => decide (site = .shape) && [Cycle.h11,.h12,.h23,.h24].all (admits xs)
  | .zones .us => decide (site = .nonempty)
  | .noZones t => decide (site = .shape) && t.region.isNone
  | .sortedZones .us => decide (site = .compare)
  | .numbering _ n => decide (site = .shape ∧ n = 1)
  | .collations kind (_::_) =>
    decide (site = if kind = .permitted then .nonempty else .shape)
  | _ => false
end JsProof.Test262.IntlLocaleInfo
