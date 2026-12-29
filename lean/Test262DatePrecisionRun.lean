import Test262DateUtcRead
import Test262DatePrecisionReceiver

/-!
Static UTC calls and observations of a single fresh ordinary instance.
Both inspection methods are pure in the projected realm. Only the
multi-field constructor branch assumes a host with local UTC.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DatePrecision
open Objects Objects.Dates
open DateUtc (compares Compared compared)
open Objects.Assign (bind_some_iff)

structure Probe where
  valueOf : Bool
  expected : DateFields.Term
  same : Bool
  deriving Repr, Lean.ToExpr

def Probe.test (p : Probe) : DateUtc.Row := ⟨[],p.expected,p.same⟩

inductive Program where
  | utc (rows : List DateUtc.Row)
  | receiver (args : List DateFields.Term) (probes : List Probe)
  deriving Repr, Lean.ToExpr

def rowOK (row : DateUtc.Row) := (compute row.arguments).any (compares row)

def check : Program → Bool
  | .utc rows => decide (rows.isEmpty = false) && rows.all rowOK
  | .receiver args probes => decide (probes.isEmpty = false) &&
    (DatePrecision.construct args).any fun e => probes.all fun p => compares p.test e

def Checked (row : DateUtc.Row) :=
  ∃ e, Computed row.arguments e ∧ Compared row e

def Observed (t : World Unit) (i : ObjectId) (e : Epoch) (p : Probe) :=
  (if p.valueOf then DateValueSlot.ValueRead realm 9 t i e
   else DateRealm.Resolved realm .getTime t i ∧
     enter t (.object i) [] (getter .getTime) = some (.normal e,t)) ∧ Compared p.test e

theorem all_visible {xs : List A} {test : A → Bool} {P : A → Prop}
    (derive : ∀ x, test x = true → P x)
    (ok : xs.all test = true) : ∀ x ∈ xs, P x := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro y member
    cases member with
    | head => exact derive x a
    | tail _ h => exact ih b y h

theorem checked (row : DateUtc.Row) (ok : rowOK row = true) : Checked row := by
  unfold rowOK at ok
  cases run : compute row.arguments with
  | none => rw [run] at ok; cases ok
  | some e =>
    rw [run] at ok
    exact ⟨e,computed run,compared ok⟩

theorem observed (available : Visible t i e) (p : Probe)
    (ok : compares p.test e = true) : Observed t i e p := by
  refine ⟨?_,compared ok⟩
  cases b : p.valueOf with
  | true => exact available.valueOf
  | false => exact ⟨available.getTime,available.entered⟩

def Verified : Program → Prop
  | .utc rows => DateStatics.Ready ∧ DateStatics.Loads 5 "UTC" (.object 9) ∧
    rows.isEmpty = false ∧ ∀ row ∈ rows, Checked row
  | .receiver args probes => probes.isEmpty = false ∧ ∃ e i t, Constructed args e ∧
    DateRealm.Created realm initial e i t ∧ ∀ p ∈ probes, Observed t i e p

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | utc rows =>
    obtain ⟨first,all⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨DateStatics.ready,DateUtc.method,of_decide_eq_true first,all_visible checked all⟩
  | receiver args probes =>
    obtain ⟨first,tests⟩ := Bool.and_eq_true_iff.mp ok
    cases run : DatePrecision.construct args with
    | none => rw [run] at tests; cases tests
    | some e =>
      rw [run] at tests
      obtain ⟨made,i,t,obj,available⟩ := allocated run
      exact ⟨of_decide_eq_true first,e,i,t,made,obj,all_visible (observed available) tests⟩

end JsProof.Test262.DatePrecision
