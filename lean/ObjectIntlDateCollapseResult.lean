import ObjectIntlDateCollapse
import ObjectIntlDateFractionZip

/-!
Equal relevant fields select the actual single-date partition for the first argument. Stamp every record shared. Compare either complete rendered strings or the indexed type/value pairs. A separate proposition exposes the assumption on the unavailable pattern table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCollapse
open DatePlain (Entry render)
open DateFraction (Row Zipped)
open Dates (Parts)

def shared (x : Entry) : Row := ⟨x,.shared⟩

structure Data where
  policy : Policy
  single : Int → List Entry
  singleBound : ∀ n, (single n).length ≤ Arrays.maxLength
  wide : Int → Int → List Row

def range (d : Data) (a b : Parts) (x y : Int) :=
  if collapses d.policy a b then (d.single x).map shared else d.wide x y

def allowed (d : Data) (a b : Parts) : Prop :=
  a.ms ≠ b.ms → gap d.policy = true

def Shared (ys : List Row) := ∀ e, e ∈ ys → e.source = .shared
def Compared (parts : Bool) (ys : List Row) (xs : List Entry) : Prop :=
  ys.map Row.part = xs ∧
  if parts then Zipped ys false else render (ys.map Row.part) = render xs

theorem collapsed (d : Data) {a b} (same : atSecond a = atSecond b) (scope : allowed d a b)
    (parts : Bool) (x y : Int) :
    let result := range d a b x y
    result = (d.single x).map shared ∧ Shared result ∧ Compared parts result (d.single x) := by
  have selected : collapses d.policy a b = true := by
    apply (exact_criterion same _).mpr
    by_cases ms : a.ms = b.ms
    · exact .inr (by rw [fraction,fraction,ms])
    · exact .inl (scope ms)
  dsimp only [range]
  rw [ite_eq_left selected]
  have projected (xs : List Entry) : (xs.map shared).map Row.part = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,ih];rfl
  have labels (xs : List Entry) : Shared (xs.map shared) := by
    induction xs with
    | nil => exact fun _ bad => nomatch bad
    | cons x xs ih =>
      intro y hit
      cases hit with
      | head => rfl
      | tail _ rest => exact ih y rest
  refine ⟨rfl,labels _,projected _,?_⟩
  cases parts
  · exact congrArg render (projected _)
  · exact DateFraction.zipped (by rw [List.length_map]; exact d.singleBound x) false

theorem would_not_collapse (d : Data) {a b} (same : atSecond a = atSecond b)
    (different : a.ms ≠ b.ms) (implicitDigits : d.policy.digits = none)
    (noStop : gap d.policy = false) (x y : Int) :
    range d a b x y = d.wide x y := by
  rw [range,diverges same different d.policy implicitDigits noStop];rfl

end JsProof.Objects.Intl.DateCollapse
