import Test262DateCarryOverflowArithmetic
import ObjectDateClipWrite

/-! Only the non-finite branches of MakeDate and UTC are needed.
UTC returns NaN before querying a time zone. The existing Date
constructor and setter have different default field sources. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

def makeDate (day time : Number) : Option Number :=
  if !day.isFinite || !time.isFinite then some .nan else none

def utc (x : Number) : Option Number := if x.isFinite then none else some .nan

def epoch : Parts := ⟨1970,0,1,0,0,0,0⟩

theorem midnight : DateRounding.Time epoch .posZero :=
  DateRounding.time_order (by decide +kernel)

inductive Site where
  | staticUTC
  | construct
  | setter
  deriving Lean.ToExpr

inductive Defaults : Site → Prop where
  | utcCall : DateRounding.Time epoch .posZero → Defaults .staticUTC
  | construct : DateRounding.Time epoch .posZero → Defaults .construct
  | setter : ReadUTC (.get true .date) (.finite 0) (.finite 1) →
      (0 : Int) % dayMs = 0 → Defaults .setter

def convert : Site → Number → Option Number
  | .construct,n => utc n
  | _,n => some n

structure Calculation (s : Site) (y m : Number) : Prop where
  defaults : Defaults s
  day : MakeDay y m (.ofNat 1) .nan
  made : makeDate .nan .posZero = some .nan
  localTime : convert s .nan = some .nan
  clip : TimeClip.Clips .nan .invalid
  result : Epoch.invalid.value = ClipWrite.arg .nan

theorem calculation {y m} (ok : overflow y m = true) (s : Site) : Calculation s y m := by
  refine ⟨?_,invalid ok,rfl,by cases s <;> rfl,TimeClip.clips .nan,rfl⟩
  cases s with
  | staticUTC => exact .utcCall midnight
  | construct => exact .construct midnight
  | setter => exact .setter (read_sound rfl) rfl

structure Written (w : World Unit) (i : ObjectId) (y m : Number) (t : World Unit) : Prop where
  target : DateRealm.Holds table.realm w i (.finite 0)
  method : DateTable.Invoked table (.set true .fullYear) w i
  slot : w.slot (.object i) = some (i,.finite 0)
  compute : Calculation .setter y m
  update : t = w.put i .invalid
  retained : t.heap = w.heap ∧ ∀ j, j ≠ i → t.internal j = w.internal j
  value : DateRealm.Holds table.realm t i .invalid
  read : DateTable.Read table t i .getTime .invalid .invalid

theorem written {w : World Unit} {i : ObjectId} {y m} (ready : DateStatic.Ready table 43 w)
    (obj : DateRealm.Holds table.realm w i (.finite 0)) (ok : overflow y m = true) :
    Written w i y m (w.put i .invalid) := by
  have next := ready.table.put (DateTable.Holds.distinct ready.table obj) .invalid
  have after : DateRealm.Holds table.realm (w.put i .invalid) i .invalid :=
    ⟨obj.node,w.put_here _ _,trivial⟩
  exact ⟨obj,DateTable.invoked ready.table rfl obj.node,
    by rw [World.slot,obj.slot];rfl,calculation ok _,rfl,
    ⟨rfl,fun _ ne => w.put_other ne _⟩,after,DateTable.time next after⟩

end JsProof.Test262.DateCarryOverflow
