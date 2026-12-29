import Test262TemporalBoundaryNames

/-!
The certificate contains no engine result. Check shape and both
tables before evaluating any pair. In particular, empty tables may
not cause the universal test to pass vacuously.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

def shape (pr : Program) :=
  decide (pr.params.kind ≠ .yearMonth ∧ 0 < pr.durations.length ∧
    pr.durations.length ≤ Arrays.maxLength ∧ 0 < pr.dates.length ∧
    pr.dates.length ≤ Arrays.maxLength) &&
    TemporalDay.unique pr.lexical && disjoint pr.lexical

def checkDurations (pr : Program) := pr.durations.all (fun x => goodDuration x.2)

def checkDates (pr : Program) := pr.dates.all (fun x => goodStart pr.params x.2)

def checkRow (pr : Program) (d : Amount) :=
  pr.dates.all fun x => checkPair pr.params pr.sub d x.2

def checkAll (pr : Program) := pr.durations.all (fun d => checkRow pr d.2)

def ready (pr : Program) := shape pr && checkDurations pr && checkDates pr && checkAll pr

structure Checked (pr : Program) : Prop where
  kind : pr.params.kind ≠ .yearMonth
  someDuration : 0 < pr.durations.length
  left : pr.durations.length ≤ Arrays.maxLength
  someDate : 0 < pr.dates.length
  right : pr.dates.length ≤ Arrays.maxLength
  fresh : TemporalDay.unique pr.lexical
  separate : disjoint pr.lexical
  durations : checkDurations pr
  dates : checkDates pr
  pairs : ∀ d ∈ pr.durations, ∀ x ∈ pr.dates, Pair pr.params pr.sub d.2 x.2

theorem checked {pr : Program} (ok : ready pr) : Checked pr := by
  obtain ⟨a,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,dates⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨c,durations⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨e,sep⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨sz,fresh⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨kind,nonemptyD,ld,nonemptyX,lx⟩ := of_decide_eq_true sz
  refine ⟨kind,nonemptyD,ld,nonemptyX,lx,fresh,sep,durations,dates,?_⟩
  intro d hd x hx
  have row := each all d hd
  exact verifiedPair (each row x hx)

structure Tables (r : Host) (pr : Program) (ds : List (Entry Amount)) (xs : List (Entry Start))
    (i j : ObjectId) (w : World S) (c : Calendars) : Prop where
  live : Live r pr.params w
  methods : Dense.Methods r w
  durations : ds.map Entry.raw = pr.durations
  dates : xs.map Entry.raw = pr.dates
  left : Dense.Table r w i (ds.map Entry.cell)
  right : Dense.Table r w j (xs.map Entry.cell)
  spans : Held (durationAt r) w c ds
  origins : Held (dateAt r pr.params) w c xs

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {pr : Program} {ds : List (Entry Amount)} {xs : List (Entry Start)}

theorem Tables.keep (h : Tables r pr ds xs i j w c) (ex : Extension w c t b) :
    Tables r pr ds xs i j t b :=
  ⟨h.live.keep ex.kept,h.methods.keep ex.kept,h.durations,h.dates,h.left.keep ex.kept,
    h.right.keep ex.kept,h.spans.keep (durationStable r) ex,
    h.origins.keep (dateStable r pr.params) ex⟩

theorem Tables.pair (h : Tables r pr ds xs i j w c) (ok : Checked pr)
    {d : Entry Amount} {x : Entry Start} (hd : d ∈ ds) (hx : x ∈ xs) :
    Pair pr.params pr.sub d.raw.2 x.raw.2 := by
  refine ok.pairs d.raw ?_ x.raw ?_
  · rw [← h.durations];exact entryMem hd
  · rw [← h.dates];exact entryMem hx

end JsProof.Test262.TemporalBoundary
