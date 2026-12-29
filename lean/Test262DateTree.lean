import ObjectPrototypeRank
import Test262DateStatic
import Test262DateValueSlot
import Test262DatePrecisionReceiver
import Test262DateFieldRealm
import Test262DateSetGridRealm
import Test262DateInstantRealm

/-!
Check every prototype edge, including those that a program never reads.
The object graph may share parents. A strict rank decrease rules out all
cycles. The separate node check excludes dangling prototype references.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTree
open Objects

open Objects.PrototypeRank

variable {S : Type}

def level : ObjectId → Nat
  | 7 => 0
  | 1 | 3 => 1
  | 2 => 2
  | 0 => 3
  | _ => 4

theorem base (m : Dates.Method) (s : S) :
    let h := (DateRealm.Example.world m s).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem methods (s : S) :
    let h := (DateTable.Example.world s).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem utc (s : S) :
    let h := (DateStatic.Example.world s).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem slot (s : S) :
    let h := (DateValueSlot.initial s).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem fields (s : S) :
    let h := (DateFieldRealm.initial s).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem precision :
    let h := DatePrecision.initial.heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem grid :
    let h := DateSetGrid.start.heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

theorem instant :
    let h := (DateInstantRealm.world []).heap
    h.Linked ∧ h.Acyclic := whole (rank := level) rfl

end JsProof.Test262.DateTree
