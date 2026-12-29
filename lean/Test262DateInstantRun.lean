import Test262DateInstantHeap

/-!
Each observed epoch is read on a fresh branded result. The failure
script is entered with a genuine Date whose slot contains NaN.
In either case the old ordinary entries and both slot maps survive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateInstant
open Objects Objects.Dates
open DateInstantRealm (realm)

structure Row where
  input : Dates.Input
  expected : Int
  deriving Lean.ToExpr

inductive Program where
  | values (rows : List Row)
  | error (input : Dates.Input) (rangeError : Bool)
  deriving Lean.ToExpr

def accepts (row : Row) :=
  match row.input.eval with
  | some (.finite n) => decide (Instant.ns n = row.expected)
  | _ => false

def check : Program → Bool
  | .values rows => !rows.isEmpty && rows.all accepts
  | .error x rangeError => rangeError && decide (x.eval = some .invalid)

inductive Observations : Store → List Row → Store → Prop where
  | done : Observations s [] s
  | next {row : Row} {s t u v : Store} {i j : ObjectId} {n : Int} {rows : List Row} :
    Construct row.input (.finite n) →
    DateRealm.Created realm s.dates (.finite n) i t.dates → t.time.internal i = none →
    Returned t i (Instant.ns n) j u →
    Harness.Returns (some true) (.big (Instant.ns n)) (.big row.expected) →
    Observations u rows v → Observations s (row :: rows) v

def RangeFailure (s : Store) (x : Dates.Input) (u : Store) :=
  Construct x .invalid ∧ ∃ (i : ObjectId) (t : Store),
    DateRealm.Created realm s.dates .invalid i t.dates ∧ t.time.internal i = none ∧
    DateInstantRealm.Bound t.dates i ∧
    enter t.dates (.object i) [] operation =
      some (.throwValue (.object t.dates.heap.nodes.length),u.dates) ∧
    TemporalInvalid.Caught target t.time u.time

def Verified (p : Program) := Good initial ∧ ∀ s, Good s → ∃ t, Good t ∧ Extends s t ∧
  match p with
  | .values rows => rows.isEmpty = false ∧ Observations s rows t
  | .error x rangeError => rangeError = true ∧ RangeFailure s x t

theorem observed {s : Store} {rows : List Row} (a : Good s)
    (ok : rows.all accepts = true) :
    ∃ t, Good t ∧ Extends s t ∧ Observations s rows t := by
  induction rows generalizing s with
  | nil => exact ⟨s,a,⟨s.dates.refl,s.time.unchanged⟩,.done⟩
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,rest⟩ := ok
    unfold accepts at head
    cases got : row.input.eval with
    | none => rw [got] at head; cases head
    | some e =>
      rw [got] at head
      cases e with
      | invalid => cases head
      | finite n =>
        have same : Instant.ns n = row.expected := of_decide_eq_true head
        obtain ⟨build,valid⟩ := construct got
        obtain ⟨i,t,made,clear,first⟩ := fresh a valid
        obtain ⟨j,u,out,next⟩ := returned (a.keep first) made.holds
        have both := first.trans next
        obtain ⟨v,later,final,steps⟩ := ih (a.keep both) rest
        exact ⟨v,later,both.trans final,.next build made clear out
          (.sameValue ((Harness.same_iff _ _).mpr (congrArg Values.Datum.big same))) steps⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨initial_good,?_⟩
  intro s a
  cases p with
  | values rows =>
    rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨t,next,ext,run⟩ := observed a ok.2
    exact ⟨t,next,ext,ok.1,run⟩
  | error x rangeError =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨build,valid⟩ := construct ok.2
    obtain ⟨i,t,made,clear,first⟩ := fresh a valid
    obtain ⟨u,called,run,caught,next⟩ := rejected (a.keep first) made.holds
    have both := first.trans next
    exact ⟨u,a.keep both,both,ok.1,build,i,t,made,clear,called,run,caught⟩

end JsProof.Test262.DateInstant
