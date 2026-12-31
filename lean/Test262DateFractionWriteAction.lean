import ObjectDateClipWrite
import Test262DateNumeric
import Test262DateFields

/-! A single primitive argument to a calendar field setter. Keep the
actual binary64 argument until the conversion step inside Update. This
projection has no observable calls between ToNumber and truncation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateFractionWrite
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateTable (Table)
open DateFields (Term truncate)
set_option exponentiation.threshold 4096

def fieldValue : Coerce S
  | .primitive (.number n),w => some (.normal (truncate n),w)
  | _,_ => none

structure Applied (r : Table) (utc : Bool) (field : Field) (w : World S) (i : ObjectId)
    (n : Number) (e : Epoch) (t : World S) : Prop where
  invoked : DateTable.Invoked r (.set utc field) w i
  number : ∀ ops, Strings.toNumber ops w.heap (ClipWrite.arg n) = some (.normal n,w.heap)
  body : Update (.set utc field) fieldValue w i [ClipWrite.arg n] (.normal e) t
  frame : t.heap = w.heap ∧ ∀ j, j ≠ i → t.internal j = w.internal j

variable {r : Table} {w t : World S} {i : ObjectId} {e : Epoch} {a : Edit}
  {utc : Bool} {f : Field} {n : Number}

theorem applied (ready : DateTable.Ready r w) (obj : DateRealm.Holds r.realm w i e)
    (ok : numericEdit (.set utc f) e [truncate n] = some a) :
    let t := a.after w i
    Applied r utc f w i n a.result t ∧ DateTable.Ready r t ∧
    DateRealm.Holds r.realm t i (a.slot e) := by
  have action := calculated ok
  have one : fieldValue (ClipWrite.arg n) w = some (.normal (truncate n),w) := rfl
  have update := Update.normal obj.slot action.positive (single action.positive one) action.operation
  exact ⟨⟨DateTable.invoked ready action.listed obj.node,fun ops => ClipWrite.to_number ops _ _,
    update,(a.frame w i).1,(a.frame w i).2.1⟩,
    ready.after (DateTable.Holds.distinct ready obj) a,DateTable.held obj action.valid⟩

theorem Applied.executes (step : Applied r utc f w i n e t) :
    enter w (.object i) [ClipWrite.arg n] (setter (.set utc f) fieldValue) = some (.normal e,t) :=
  step.body.run

theorem Applied.unique {out : Epoch} {u : World S} (a : Applied r utc f w i n e t)
    (b : Applied r utc f w i n out u) : e = out ∧ t = u := by
  obtain ⟨h,k⟩ := a.body.unique b.body
  cases h
  exact ⟨rfl,k⟩

end JsProof.Test262.DateFractionWrite
