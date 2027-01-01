import FlowTemporalSpanSeriesOffsets

/-!
Every accepted program can run using offsets computed from its source alone.
The exit binding invariant and the preserved API give the preconditions for
running a subsequent fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open TemporalPrecision (get)
variable {env : Env Point} {ls : List Instruction}

theorem bound_after (bound : Bound m.base w env loc)
    (eq : evaluate strict ctx m fn loc env ls w = some (dest,z)) :
    Bound m.base z (endEnv env ls) dest := by
  have run := computed.mp eq
  clear eq
  induction ls generalizing env loc w with
  | nil => cases TemporalWorld.trace_iff.mp run; exact bound
  | cons ins ls ih =>
    rw [Segment,annotate,compile,TemporalWorld.bind_iff] at run
    obtain ⟨_,_,one,more⟩ := run
    have step := instruction_iff.mp (TemporalWorld.trace_iff.mp one)
    apply ih _ more
    cases ins with
    | declare =>
      obtain ⟨_,_,_,_,ok,made,rfl⟩ := step
      obtain ⟨ext,held⟩ := TemporalDeltaComposition.after_create made
      rw [transfer,built_iff.mpr ok]
      exact .cons held (bound.more ext)
    | compare =>
      obtain ⟨⟨_,_,_,_,_,_,_,_,call⟩,rfl⟩ := step
      exact bound.more (frame call).1

private theorem aligned (ok : arg.eval env = some b) : Aligned arg b (rightZone env arg) := by
  intro name eq
  subst arg
  rw [Operand.eval] at ok
  rw [rightZone,zone,ok]
  rfl

theorem progress (strict : Bool) (home : Home m fn ctx w) (bound : Bound m.base w env loc)
    (ok : verifies ctx env ls = true) :
    ∃ dest z, Segment strict ctx m fn loc (annotate env ls) w dest z := by
  induction ls generalizing w env loc with
  | nil => exact ⟨_,_,TemporalWorld.trace_iff.mpr .done⟩
  | cons ins tail ih =>
    cases ins with
    | declare x src =>
      rw [verifies] at ok
      cases v : src.point with
      | none => rw [v] at ok; cases ok
      | some p =>
        simp only [v,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨data,valid⟩ := built v
        have api : Api m src.family w := ok.1.1.symm ▸ home.source
        obtain ⟨id,t,created,held,wt⟩ := TemporalRound.create m.base w valid
        obtain ⟨dest,z,rest⟩ := ih (home.keep wt) (.cons held (bound.more wt)) ok.2
        refine ⟨dest,z,?_⟩
        rw [Segment,annotate,compile,TemporalWorld.bind_iff,transfer,built_iff.mpr data]
        exact ⟨_,_,TemporalWorld.trace_iff.mpr (instruction_iff.mpr
          ⟨ok.1.1,path api strict,id,p,data,created,rfl⟩),rest⟩
    | compare x y q =>
      rw [verifies] at ok
      cases left : get x env <;> rw [left] at ok
      · cases ok
      cases right : y.eval env <;> rw [right] at ok
      · cases ok
      rename_i a b
      simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨fa,_,method⟩,good⟩,later⟩ := ok
      obtain ⟨i,l,first⟩ := bound.fetch left
      obtain ⟨value,supplied,valid⟩ := operand bound right
      have resolved : TemporalDelta.site a q.since = ctx.site := by
        rw [TemporalDelta.site,Context.site,fa,method]
      have live : Live m.base (TemporalDelta.site a q.since) w := resolved.symm ▸ home.live
      obtain ⟨t,step,wt⟩ := call strict live home.clean first supplied valid good
      obtain ⟨dest,z,rest⟩ := ih (home.keep wt) (bound.more wt) later
      have receiver : a.offset = zone env x := by rw [zone,left];rfl
      refine ⟨dest,z,?_⟩
      rw [Segment,annotate,compile,TemporalWorld.bind_iff]
      exact ⟨_,_,TemporalWorld.trace_iff.mpr (instruction_iff.mpr
        ⟨⟨i,a,b,value,l,resolved,receiver,aligned right,step⟩,rfl⟩),rest⟩

theorem canonical_result (strict : Bool) (home : Home m fn ctx w) (bound : Bound m.base w env loc)
    (ok : verifies ctx env ls = true) :
    ∃ dest z, evaluate strict ctx m fn loc env ls w = some (dest,z) ∧
      Runs strict ctx m fn loc ls w z ∧ Home m fn ctx z ∧ Bound m.base z (endEnv env ls) dest ∧
      w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + count ls ∧
      z.symbol = w.symbol := by
  obtain ⟨dest,z,h⟩ := progress strict home bound ok
  have eq := computed.mpr h
  have run := projected eq
  exact ⟨dest,z,eq,run.1,home.keep run.2.1,bound_after bound eq,run.2⟩

end JsProof.Test262.TemporalSpanSeriesComposition
