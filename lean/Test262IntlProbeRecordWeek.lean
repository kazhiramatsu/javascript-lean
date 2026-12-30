import ObjectIntlWeekSequence
import Test262IntlProbeRecordChange
import Test262IntlLocaleRangeNumbers

/-!
The helper mutates the first returned week record. All later
reads operate on independently allocated week records. The nonempty
and ordering hypotheses are the requirements of Table 27.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open Intl.Info
open Intl.Options (ascii field)
open IntlLocaleRange (codec)
open ArrayCallback (indexValue)

set_option exponentiation.threshold 4096

theorem firstTrial (d : Day) :
    ProbeOK (indexValue d.ordinal) (indexValue (d.ordinal-1)) := by
  cases d <;> constructor
  all_goals first | kernel_rfl | decide

theorem decimalDay (d : Day) : codec.asText (indexValue d.ordinal) =
    some (.normal (decimal d)) := by cases d <;> kernel_rfl

structure WeekChecked (h : Classes.Store) (p a : ObjectId) (w : Week) : Prop where
  ready : WeekResult h p a w
  keys : ∀ i, (weekObject p i w).ownKeys = [field "firstDay",field "weekend"]
  changed : ∃ t, IntlResolved.Tested h.nodes.length (weekState h p a w)
    [(ascii "firstDay",indexValue w.firstDay.ordinal),
     (ascii "weekend",.object (allocated p h).2.nodes.length)] t
  first : 1 ≤ w.firstDay.ordinal ∧ w.firstDay.ordinal ≤ 7
  each : ∀ d ∈ w.weekend, (1 ≤ d.ordinal ∧ d.ordinal ≤ 7) ∧
    codec.asText (indexValue d.ordinal) = some (.normal (decimal d))
  nonempty : w.weekend ≠ []
  sorted : ∀ ys, ArraySort.Stable (numerical 0 w.weekend) ys →
    ys.map ArraySort.Entry.value = dayList w

theorem weekChecked (h : Classes.Store) (p a : ObjectId) {w} (ok : Table27 w) :
    WeekChecked h p a w := by
  have created := week_result h p a w
  refine ⟨created,fun _ => rfl,?_,range _,fun _ _ => ⟨range _,decimalDay _⟩,
    ok.nonempty,fun _ stable => sorted_days ok stable⟩
  exact twice created.record (created.first _) (created.days _) (by decide)
    (firstTrial _) (sentinel _)

end JsProof.Test262.IntlProbeRecord
