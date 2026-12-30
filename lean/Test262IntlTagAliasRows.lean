import ObjectIntlTagAliasHelper
import Test262IntlTagOrderRun
import Test262IntlTagAliasProgram
import ObjectStringSegment
import ObjectStringCase

/-!
Distinct coordinates for the six tables. A subdivision region comes from
the preferred value, using String.prototype.substring and full Unicode
uppercasing. Ordinary enumeration determines each subsequent pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagAlias
open Values Objects


open Intl.TagAlias (alias Replaced replaced)
open Intl.TagOrder (ordinary Entries entries)
open Intl.Options (ascii)
open IntlTagOrder (fields)
open Strings.Casing (transform Transformed)
open Strings (Segment)

def region (v : Text) :=
  transform .upper (Segment.substring.answer v (.natural 0) (some (.natural 2)))

def lead (k : Field) (v : Text) :=
  if k = .subdivision then ascii "und-" ++ region v ++ ascii "-u-sd-" else k.start

def row (k : Field) (xy : Text × Text) :=
  let first := lead k xy.2
  alias (first ++ xy.1) (first ++ xy.2)

structure Checked (k : Field) (x y : Text) : Prop where
  country : k = .subdivision →
    Transformed .upper (Segment.substring.answer y (.natural 0) (some (.natural 2))) (region y)
  observed : Replaced (lead k y ++ x) (lead k y ++ y)

inductive Each (k : Field) : Rows → Prop where
  | stop : Each k []
  | step : Checked k x y → Each k xs → Each k ((x,y)::xs)

def table (k : Field) (xs : Rows) :=
  decide (xs.length = k.size) && ordinary (fields xs) &&
  decide ((fields xs).length ≤ Arrays.maxLength) && xs.all (row k)

structure Table (k : Field) (xs : Rows) : Prop where
  count : xs.length = k.size
  order : Entries (fields xs)
  visits : Each k xs

theorem each {k xs} (ok : xs.all (row k) = true) : Each k xs := by
  induction xs with
  | nil => exact .stop
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step ⟨fun _ => Strings.Casing.transform_iff.mp rfl,replaced ok.1⟩ (ih ok.2)

theorem visited {k xs} (ok : table k xs = true) : Table k xs := by
  rw [table,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,entries ok.1.1.2 ok.1.2,each ok.2⟩

end JsProof.Test262.IntlTagAlias
