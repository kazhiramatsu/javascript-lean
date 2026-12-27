import Test262ArgumentsLinks

/-! Small-step execution of the live parameter map. Each step
requires a valid descriptor judgment, then updates the parameter
map against the surviving object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

variable {strict helper : Bool} {m n final : Frame} {s : Statement}
  {ss : List Statement} {p : Program}

def Entered (strict : Bool) (p : Program) (m : Frame) : Prop :=
  ∃ vs i h, p.args.mapM scalarValue = some vs ∧
    actuals fresh vs = some (.normal (.object i),h) ∧ m = setup strict p vs h i

theorem enter_iff : enter strict p = some m ↔ Entered strict p m := by
  unfold enter Entered
  constructor
  · intro ok
    obtain ⟨vs,values,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,h⟩,created,done⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal v =>
      cases v with
      | object i => cases done; exact ⟨vs,i,h,values,created,rfl⟩
      | _ => cases done
    | _ => cases done
  · rintro ⟨vs,i,h,values,created,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨vs,values,Assign.bind_some_iff.mpr ⟨_,created,rfl⟩⟩

def Transition (strict helper : Bool) (m : Frame) (s : Statement) (n : Frame) : Prop :=
  ∃ a b o, Acts strict helper m.heap s a ∧ propagate m.id a m.links s = some b ∧
    b.node m.id = some o ∧ Refreshed o b m.links n.heap n.links ∧ n.id = m.id

theorem advance_iff :
    advance strict helper m s = some n ↔ Transition strict helper m s n := by
  unfold advance Transition
  constructor
  · intro ok
    obtain ⟨a,stmt,second⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,push,third⟩ := Assign.bind_some_iff.mp second
    obtain ⟨o,node,last⟩ := Assign.bind_some_iff.mp third
    obtain ⟨⟨t,rest⟩,pull,eq⟩ := Assign.bind_some_iff.mp last
    cases eq
    exact ⟨a,b,o,step_iff.mp stmt,push,node,sync_iff.mp pull,rfl⟩
  · rintro ⟨a,b,o,stmt,push,node,pull,id⟩
    exact Assign.bind_some_iff.mpr ⟨a,step_iff.mpr stmt,Assign.bind_some_iff.mpr ⟨b,push,
      Assign.bind_some_iff.mpr ⟨o,node,Assign.bind_some_iff.mpr ⟨_,sync_iff.mpr pull,
        (by rw [← id]; rfl)⟩⟩⟩⟩

theorem Transition.no_new_links (step : Transition strict helper m s n) {l : Link}
    (survives : l ∈ n.links) : l ∈ m.links := by
  obtain ⟨_,_,_,_,_,_,update,_⟩ := step
  exact update.no_new_links survives

theorem Transition.identity (step : Transition strict helper m s n) : n.id = m.id := by
  obtain ⟨_,_,_,_,_,_,_,same⟩ := step
  exact same

inductive Steps (strict helper : Bool) : Frame → List Statement → Frame → Prop where
  | done (m : Frame) : Steps strict helper m [] m
  | next {m n t : Frame} {s : Statement} {ss : List Statement} :
    Transition strict helper m s n → Steps strict helper n ss t → Steps strict helper m (s::ss) t

theorem execute_iff :
    execute strict helper m ss = some final ↔ Steps strict helper m ss final := by
  constructor
  · induction ss generalizing m with
    | nil => intro ok; cases ok; exact .done _
    | cons head tail ih =>
      rw [execute]
      intro ok
      obtain ⟨n,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next (advance_iff.mp first) (ih rest)
  · intro run
    induction run with
    | done => rfl
    | next first _ ih =>
      rw [execute]
      exact Assign.bind_some_iff.mpr ⟨_,advance_iff.mpr first,ih⟩

theorem Steps.no_relink (run : Steps strict helper m ss final) {l : Link}
    (lost : l ∉ m.links) : l ∉ final.links := by
  induction run with
  | done => exact lost
  | next step _ ih => exact ih (fun mem => lost (step.no_new_links mem))

theorem Steps.identity (run : Steps strict helper m ss final) : final.id = m.id := by
  induction run with
  | done => rfl
  | next step _ ih => exact ih.trans step.identity

theorem Steps.unique {other : Frame} (one : Steps strict helper m ss final)
    (two : Steps strict helper m ss other) : final = other :=
  Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))

def Executed (strict helper : Bool) (p : Program) (t : Frame) : Prop :=
  ∃ m, Entered strict p m ∧ Steps strict helper m p.body t

theorem invoke_iff : invoke strict helper p = some final ↔ Executed strict helper p final := by
  unfold invoke Executed
  constructor
  · intro ok
    obtain ⟨m,start,body⟩ := Assign.bind_some_iff.mp ok
    exact ⟨m,enter_iff.mp start,execute_iff.mp body⟩
  · rintro ⟨m,start,body⟩
    exact Assign.bind_some_iff.mpr ⟨m,enter_iff.mpr start,execute_iff.mpr body⟩

theorem Executed.no_strict_aliases (run : Executed true helper p final) : final.links = [] := by
  obtain ⟨m,⟨vs,i,h,_,_,rfl⟩,steps⟩ := run
  cases eq : final.links with
  | nil => rfl
  | cons l ls =>
    have no := steps.no_relink (l := l) (by rw [strict_unmapped]; intro mem; cases mem)
    rw [eq] at no
    exact False.elim (no (.head _))

end JsProof.Test262.ArgumentScripts
