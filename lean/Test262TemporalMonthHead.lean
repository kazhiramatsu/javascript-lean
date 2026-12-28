import Test262TemporalMonthGlobals

/-!
Only the computed-table source uses let. Restore the surrounding
lexical environment after each turn, keeping the updated global object.
The two var heads leave the actual final year value observable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open ArrayCallback (indexValue)
open TopLevel (Env globalWrite varProperty)
variable {S : Type} {w : World S} {r : Realm} {p : Program} {row : Row}
  {id : Option ObjectId} {env out : Env} {strict : Bool}

inductive Head (strict : Bool) (p : Program) (row : Row)
    (env active : Env) : Option ObjectId → Prop where
  | entries {u j} : p.source = .entries →
      env.assign (.script strict) year (yearText row.year) = some u →
      u.assign (.script strict) days (.object j) = some active →
      active.read (.script strict) days = some (.object j) →
      Head strict p row env active (some j)
  | numeric {j} : p.source = .computed →
      (env.push year TopLevel.Kind.mutable.initial).read (.script strict) year = none →
      (env.push year TopLevel.Kind.mutable.initial).initialize year (indexValue row.year) = some active →
      env.target = active.target → Head strict p row env active (some j)
  | simple {d a b c} : p.source = .condition d a b c →
      env.assign (.script strict) year (indexValue row.year) = some active →
      Head strict p row env active none

-- Drop only a lexical iteration binding. A var assignment remains an
-- ordinary global data property, including after the last iteration.
def leave (env after : Env) : Env := ⟨after.target,env.locals⟩

def Active (strict : Bool) (p : Program) (row : Row) (id : Option ObjectId)
    (env active : Env) :=
  Head strict p row env active id ∧
  active.read (.script strict) year = some (yearAtom p row.year).value ∧
  Global active month ∧
  ∀ out, CountedLoop.Finished active month strict (p.stop row) out →
    Vars p (leave env out) ∧ (leave env out).read (.script strict) month =
      some (indexValue (p.stop row)) ∧
    (p.source = .computed → out.target.own year = env.target.own year) ∧
    (p.source ≠ .computed → (leave env out).read (.script strict) year =
      some (yearAtom p row.year).value) ∧
    (p.source = .entries → ∀ i, id = some i →
      (leave env out).read (.script strict) days = some (.object i))

theorem read_at {k : Key} {v : Objects.Value} (strict : Bool)
    (absent : TopLevel.find k env.locals = none) (data : env.target.own k = some (varProperty v)) :
    env.read (.script strict) k = some v := by
  simp only [Env.read,absent,data,varProperty]

theorem finishMonth (h : Vars p env) {u : Env} {n}
    (done : CountedLoop.Finished u month strict n out) :
    Global (leave env out) month ∧
      (leave env out).read (.script strict) month = some (indexValue n) :=
  ⟨⟨h.counter.1,_,done.descriptor⟩,read_at (env:=leave env out) strict h.counter.1 done.descriptor⟩

theorem head (strict : Bool) (h : Vars p env) (bound : Bound r p row w id) :
    ∃ active, Active strict p row id env active := by
  cases bound with
  | @entry j src _ =>
    have gy := h.named (by rw [src];intro;contradiction)
    have gd := h.values src
    let x := yearText row.year
    let u := globalWrite env year x
    let v := globalWrite u days (.object j)
    have reads : v.target.own year = some (varProperty x) :=
      (Object.own_put_other _ (by decide : year ≠ days) _).trans (Object.own_put ..)
    have val : (yearAtom p row.year).value = x := by rw [yearAtom,src];rfl
    refine ⟨v,.entries src (gy.assign strict x)
      ((gd.keep (by decide : days ≠ year) x).assign strict _) (TopLevel.read_script
        (env:=u) gd.1 strict _),?_,(h.counter.keep (by decide : month ≠ year) x).keep
        (by decide : month ≠ days) _,?_⟩
    · rw [val]; exact read_at (env:=v) strict gy.1 reads
    intro out done
    have fy := (done.kept.2.2 year (by decide)).trans reads
    have fd := (done.kept.2.2 days (by decide)).trans (Object.own_put u.target days
      (varProperty (.object j)))
    have mon := finishMonth h done
    rw [val]
    refine ⟨⟨mon.1,fun _ => ⟨gy.1,_,fy⟩,fun _ => ⟨gd.1,_,fd⟩⟩,mon.2,
      by intro e;rw [src] at e;contradiction,fun _ => read_at (env:=leave env out) strict gy.1 fy,?_⟩
    intro _ i eq
    cases eq
    exact read_at (env:=leave env out) strict gd.1 fd
  | @computed i j o src _ _ _ =>
    let u := env.push year TopLevel.Kind.mutable.initial
    let v := u.push year ⟨some (indexValue row.year),true⟩
    have absent : TopLevel.find month v.locals = none := by
      simp only [v,u,Env.push,TopLevel.find_other _ (by decide : year ≠ month)]
      exact h.counter.1
    refine ⟨v,.numeric src (TopLevel.read_head ..) (TopLevel.initialize_head ..) rfl,
      ?_,⟨absent,h.counter.2⟩,?_⟩
    · rw [yearAtom,src]
      exact TopLevel.read_head ..
    intro out done
    have mon := finishMonth h done
    have no : p.source = .entries → False := by intro e;rw [src] at e;contradiction
    exact ⟨⟨mon.1,fun ne => False.elim (ne src),fun e => False.elim (no e)⟩,mon.2,
      fun _ => done.kept.2.2 year (by decide),fun ne => False.elim (ne src),
      fun e => False.elim (no e)⟩
  | @choice d a b c src =>
    have gy := h.named (by rw [src];intro;contradiction)
    let v := globalWrite env year (indexValue row.year)
    have val : (yearAtom p row.year).value = indexValue row.year := by rw [yearAtom,src];rfl
    refine ⟨v,.simple src (gy.assign strict _),?_,h.counter.keep (by decide : month ≠ year) _,?_⟩
    · rw [val];exact TopLevel.read_script gy.1 strict _
    intro out done
    have mon := finishMonth h done
    have no : p.source = .entries → False := by intro e;rw [src] at e;contradiction
    have fy := (done.kept.2.2 year (by decide)).trans
      (Object.own_put env.target year (varProperty (indexValue row.year)))
    rw [val]
    exact ⟨⟨mon.1,fun _ => ⟨gy.1,_,fy⟩,fun e => False.elim (no e)⟩,mon.2,
      by intro e;rw [src] at e;contradiction,fun _ => read_at (env:=leave env out) strict gy.1 fy,
      fun e => False.elim (no e)⟩

end JsProof.Test262.TemporalMonth
