import Test262ScalarArgumentCall
import ObjectArrayCreate
import Test262GlobalConstructorNew
import Test262NumberSurfaceConstants

/-!
Observable allocation projections for the closed constructors and array literals. The number predicates keep the wrapper object distinct from its internal datum. A call to the empty Function constructor is covered only when the host permits compilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)

inductive Shape where
  | plain | array | function | now | epoch
  | text (arg : Option Text)
  | bool (arg : Option Bool)
  | number (arg : Option Number)
  | singleton (entry : Number)
  deriving Repr, Lean.ToExpr

open GlobalConstructor (EvaluateNew run_new)
open BoxedBrand (Family ThisValue)

def scalarSlot (i : ObjectId) (d : Datum) : BoxedBrand.Slots := [(i,d)]

def fits (f : Family) (i : ObjectId) (d : Datum) : Prop :=
  ThisValue f (scalarSlot i d) (.object i) d

theorem filled (f : Family) (h : f.accepts d = true) : fits f i d :=
  .boxed (BoxedBrand.private_slot [] i d) h

def entry (n : Number) := Objects.Value.primitive (.number n)

def singleton (n : Number) :=
  Arrays.build (some 0) 1 [some (entry n)]

/-- The allocated receiver is represented by a fresh identity and the
projection for the selected operation. A zero-argument Date does not
expose its time value to Boolean or any static Number predicate. -/
def Made (i : ObjectId) : Shape → Prop
  | .plain => EvaluateNew .object .none i (.normal i) (i+1)
  | .array => Arrays.construct (some 0) [] = some (Arrays.build (some 0) 0 [])
  | .function => EvaluateNew .function .none i (.normal i) (i+1)
  | .epoch => EvaluateNew .date (.decimal 0) i (.normal i) (i+1)
  | .now => ∀ n : Number, Constructors.Initialized n .dateNow (.prototype "Date")
      [.time n,.instance "Date"]
  | .text x => fits .string i (.text (x.getD []))
  | .bool x => fits .boolean i (.flag (x.getD false))
  | .number x => fits .number i (.number (x.getD .posZero))
  | .singleton n =>
    Arrays.literal (some 0) [some (entry n)] = some (singleton n) ∧
    (singleton n).own (Assign.indexKey 0) = some (.fresh (entry n))

theorem made (i : ObjectId) (s : Shape) : Made i s := by
  cases s with
  | plain => exact run_new (k:=.object) (args:=.none) rfl i
  | array => exact Arrays.construct_empty _
  | function => exact run_new (k:=.function) (args:=.none) rfl i
  | epoch => exact run_new (k:=.date) (args:=.decimal 0) rfl i
  | now => exact fun _ => .dateNow
  | text | number | bool => exact filled _ rfl
  | singleton n =>
    have literal : Arrays.literal (some 0) [some (entry n)] = some (singleton n) := rfl
    exact ⟨literal,Arrays.literal_slot literal 0 (by decide)⟩

theorem object_result (i : ObjectId) (s : Shape) (p : Predicate) :
    Made i s ∧ Returned (.object i) .boolean (.flag true) ∧
    Returned (.object i) (.number p) (.flag false) :=
  ⟨made i s,.boolean,.rejected p (fun _ h => by cases h)⟩

end JsProof.Test262.ScalarArgument
