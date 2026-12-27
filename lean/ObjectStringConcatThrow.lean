import ObjectStringBuildLaws

/-! An exception identifies the exact processed prefix. A normal
primitive argument cannot change the heap. A failing argument keeps
all earlier effects and leaves the entire remaining suffix untouched. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text Datum)

inductive Aborts (ops : Ops S) (budget : Nat) (e : Value) :
    Heap S → Text → List Value → Heap S → List Event → Prop where
  | stop : toText ops h v = some (.throwValue e,t) →
      Aborts ops budget e h s (v :: xs) t [.text v (.throwValue e)]
  | next : toText ops h v = some (.normal q,t) → Fits budget (s.length+q.length) →
      Aborts ops budget e t (s ++ q) rest u events →
      Aborts ops budget e h s (v :: rest) u (.text v (.normal q) :: events)

variable {S : Type} {ops : Ops S} {h t u : Heap S} {s q result : Text}
    {v e : Value} {budget : Nat} {events : List Event} {args : List Value}

theorem primitive_keeps (ok : toText ops h (.primitive d) = some (.normal s,t)) : t = h := by
  obtain ⟨out,_,hit⟩ := Assign.map_some (show
    (ops.codec.asText (.primitive d)).map (fun c => (c,h)) = some (.normal s,t) from ok)
  cases hit
  rfl

theorem Appends.unchanged {ds : List Datum}
    (ok : Appends ops budget h s (ds.map Value.primitive) result u events) : u = h := by
  induction ds generalizing h s events with
  | nil => cases ok;rfl
  | cons d ds ih =>
    cases ok with
    | next step _ more => exact (ih more).trans (primitive_keeps step)

theorem throw_step {k : Text → Recipe} :
    (Recipe.ask (.text v) k).run ops h = some ⟨.throwValue e,u,events⟩ ↔
      (toText ops h v = some (.throwValue e,u) ∧ events = [.text v (.throwValue e)]) ∨
      ∃ s t tail, toText ops h v = some (.normal s,t) ∧
        (k s).run ops t = some ⟨.throwValue e,u,tail⟩ ∧ events = .text v (.normal s) :: tail := by
  constructor
  · rw [Recipe.run,Request.invoke]
    cases step : toText ops h v with
    | none => intro hit;cases hit
    | some pair =>
      obtain ⟨c,t⟩ := pair
      intro hit
      cases c with
      | typeError => cases hit
      | throwValue => cases hit;exact .inl ⟨rfl,rfl⟩
      | normal s =>
        obtain ⟨⟨c,z,es⟩,rest,eq⟩ := Assign.map_some hit
        cases eq
        exact .inr ⟨s,t,es,rfl,rest,rfl⟩
  · rintro (⟨fail,rfl⟩|⟨s,t,tail,step,rest,rfl⟩)
    · rw [Recipe.run,Request.invoke,fail];rfl
    · rw [Recipe.run,Request.invoke,step];dsimp only;rw [rest];rfl

theorem aborts_iff :
    (concat budget s args).run ops h = some ⟨.throwValue e,u,events⟩ ↔
      Aborts ops budget e h s args u events := by
  constructor
  · intro hit
    induction args generalizing h s events with
    | nil => cases hit
    | cons v vs ih =>
      rw [concat] at hit
      rcases throw_step.mp hit with ⟨fail,rfl⟩|⟨q,t,tail,step,more,rfl⟩
      · exact .stop fail
      · split at more
        next fits => exact .next step fits (ih more)
        next => cases more
  · intro done
    induction done with
    | stop fail => exact concat_throws _ _ _ fail
    | next step fit _ ih => exact concat_next step fit ih

theorem Aborts.cut (done : Aborts ops budget e h s args u events) :
    ∃ prior x suffix t text log, args = prior ++ x :: suffix ∧
      Appends ops budget h s prior text t log ∧ toText ops t x = some (.throwValue e,u) ∧
      events = log ++ [.text x (.throwValue e)] := by
  induction done with
  | stop fail => exact ⟨[],_,_,_,_,[],rfl,.empty,fail,rfl⟩
  | next step fit _ ih =>
    obtain ⟨prior,x,suffix,t,text,log,left,steps,fail,right⟩ := ih
    rw [left,right]
    exact ⟨_ :: prior,x,suffix,t,text,_ :: log,rfl,.next step fit steps,fail,rfl⟩

theorem stopped_iff :
    Method.concat.run budget ops h v args = some ⟨.throwValue e,u,events⟩ ↔
      nullish v = false ∧
      ((toText ops h v = some (.throwValue e,u) ∧ events = [.text v (.throwValue e)]) ∨
      ∃ s t tail, toText ops h v = some (.normal s,t) ∧
        Aborts ops budget e t s args u tail ∧ events = .text v (.normal s) :: tail) := by
  rw [Method.run,Method.recipe]
  split
  next bad =>
    exact ⟨fun hit => (by cases hit),fun ok => False.elim (Bool.noConfusion (bad.symm.trans ok.1))⟩
  next good =>
    rw [throw_step]
    constructor
    · intro hit
      refine ⟨Bool.eq_false_iff.mpr good,?_⟩
      rcases hit with fail|⟨s,t,tail,step,rest,eq⟩
      · exact .inl fail
      · exact .inr ⟨s,t,tail,step,aborts_iff.mp rest,eq⟩
    · intro hit
      rcases hit.2 with fail|⟨s,t,tail,step,rest,eq⟩
      · exact .inl fail
      · exact .inr ⟨s,t,tail,step,aborts_iff.mpr rest,eq⟩

end JsProof.Objects.Strings.Build
