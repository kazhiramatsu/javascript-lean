import Test262KeyedEffectsActions

/-!
Terminal next advances the source's explicit counter, but never reads
a value getter. Closing a counting iterator increments only returnCalls.
All successful transitions preserve the receiver table invariant.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {reg : Keyed.Registered} {s t z : Effects} {v : V} {b : Bool} {arg : Protocol}
  {f : Feed} {a : Keyed.Combine.Answer} {p q : Keyed.Combine.Point}
  {op : Operation} {obs : Traced} {vs : List Datum}

theorem end_getter (done : atSlot obs.values s.index = none) :
    (traceStep obs s).1 = none ∧
    (traceStep obs s).2.events = s.events ++ [obs.callNext,obs.readDone] ∧
    (traceStep obs s).2.index = s.index := by
  rw [traceStep,done]
  refine ⟨rfl,?_,rfl⟩
  change ((s.log _).log _).events = _
  rw [pushed,pushed,List.append_assoc];rfl

theorem value_getter {d : Datum} (value : atSlot obs.values s.index = some d) :
    (traceStep obs s).1 = some (.primitive d) ∧
    (traceStep obs s).2.events = s.events ++ [obs.callNext,obs.readDone,obs.readValue] ∧
    (traceStep obs s).2.index = s.index+1 := by
  rw [traceStep,value]
  refine ⟨rfl,?_,rfl⟩
  change (((s.log _).log _).log _).events = _
  rw [pushed,pushed,pushed,List.append_assoc,List.append_assoc];rfl

theorem counted_calls (vs : List Datum) (s : Effects) :
    (counted vs s).2.index = s.index+1 ∧ (counted vs s).2.returns = s.returns := by
  unfold counted
  cases atSlot vs s.index <;> exact ⟨rfl,rfl⟩

theorem return_called (ok : close (.counting vs) s = some t) :
    t.index = s.index ∧ t.returns = s.returns+1 ∧ t.closed = true := by
  obtain ⟨_,_,done⟩ := unpack ok
  cases done;exact ⟨rfl,rfl,rfl⟩

theorem close_counted {xs : Keyed.Table}
    (feed : arg.feed = .counting vs)
    (step : Keyed.Combine.Step (hooks arg) op s z q (.pull xs))
    (got : (hooks arg).next s = some (some v,t))
    (early : Keyed.Combine.breaks op v t.live = true) :
    q = .done (.truth false) ∧ z.index = s.index+1 ∧ z.returns = s.returns+1 := by
  obtain ⟨closed,done⟩ := (Keyed.Combine.close_on_break got early xs).mp step
  change close arg.feed t = _ at closed
  change pull arg.feed s = _ at got
  rw [feed] at closed got
  obtain ⟨num,ret,_⟩ := return_called closed
  obtain ⟨_,_,eq⟩ := unpack got
  obtain ⟨n,r⟩ := counted_calls vs s
  have result : counted vs s = (some v,t) := Option.some.inj eq
  rw [result] at n r
  exact ⟨done,num.trans n,ret.trans (congrArg Nat.succ r)⟩

theorem Probed.valid {fallback : Reply} {arms : List Arm}
    (proof : Probed v fallback s arms b z) (start : Keyed.Valid reg .set s.live) :
    Keyed.Valid reg .set z.live := by
  induction proof with
  | ending _ => exact start
  | skip _ _ ih => exact ih start
  | returned _ edits _ _ => exact edits.valid start
  | next _ edits _ _ ih => exact ih (edits.valid start)

theorem opened_valid (opened : beginKeys arg s = some t) (start : Keyed.Valid reg .set s.live) :
    Keyed.Valid reg .set t.live := by
  obtain ⟨_,_,done⟩ := unpack opened
  have ok := (edits_iff.mp (rfl : applyAll s arg.callKeys = _)).valid start
  dsimp only at done
  cases h : arg.feed <;> rw [h] at done <;> cases done <;> exact ok

theorem next_valid {out : Option V} (ok : pull f s = some (out,t))
    (start : Keyed.Valid reg .set s.live) : Keyed.Valid reg .set t.live := by
  obtain ⟨_,_,done⟩ := unpack ok
  cases f with
  | forbidden | failingGenerator => cases done
  | generator ys =>
    have eq : genStep ys s = (out,t) := Option.some.inj done
    unfold genStep at eq
    split at eq
    · cases eq;exact start
    · cases eq;exact (edits_iff.mp rfl).valid start
  | changing source =>
    have eq : changeStep source s = (out,t) := Option.some.inj done
    unfold changeStep at eq
    dsimp only at eq
    split at eq <;> split at eq <;> cases eq <;>
      first | exact start | exact (edits_iff.mp rfl).valid start
  | tracing o =>
    have eq : traceStep o s = (out,t) := Option.some.inj done
    unfold traceStep at eq
    split at eq <;> cases eq <;> exact start
  | counting ds =>
    have eq : counted ds s = (out,t) := Option.some.inj done
    unfold counted at eq
    split at eq <;> cases eq <;> exact start

theorem close_live (ok : close f s = some t) : t.live = s.live := by
  obtain ⟨_,_,done⟩ := unpack ok
  cases f <;> cases done <;> rfl

theorem step_live (step : Keyed.Combine.Step (hooks arg) op s t q p)
    (start : Keyed.Valid reg .set s.live) : Keyed.Valid reg .set t.live := by
  cases p with
  | done _ => cases step
  | start _ =>
    rw [Keyed.Combine.Step] at step
    split at step
    · rw [step.2];exact start
    · rw [step.2];exact start
    · exact opened_valid step.1 start
  | ask _ _ =>
    rcases step with ⟨_,_,rfl⟩|⟨_,_,_,_,hit,_⟩
    · exact start
    · obtain ⟨_,edits,visit⟩ := has_sound hit
      exact visit.valid (edits.valid start)
  | pull _ =>
    rcases step with ⟨next,_⟩|⟨_,next,_,_⟩|⟨_,_,next,_,closed,_⟩
    · exact next_valid next start
    · exact next_valid next start
    · rw [close_live closed]
      exact next_valid next start

theorem runs_live (run : Keyed.Combine.Runs (hooks arg) op s p a z)
    (start : Keyed.Valid reg .set s.live) : Keyed.Valid reg .set z.live := by
  induction run with
  | endOf => exact start
  | more one _ ih => exact ih (step_live one start)
end JsProof.Test262.KeyedEffects
