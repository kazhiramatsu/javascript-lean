import Test262AsyncYieldStarEngine

/-!
The checker's schedule constrains a trace and never supplies a job to the engine. A matching head is necessary at each step and the actual queue must be empty at the end.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open AsyncEdge (bind_some)

inductive Mark where
  | unwrap | thenJob | wrap | inner | body | observe | recover | report
  deriving Repr, DecidableEq

def label (j : Job) : Mark :=
  match j.1 with
  | .resumeReturn .. => .unwrap
  | .assimilate .. => .thenJob
  | .wrap .. => .wrap
  | .inner .. => .inner
  | .body .. => .body
  | .observer .. => .observe
  | .finish _ paired => if paired then .report else .recover

def schedule (asyncMode : Bool) (op : Method) : List Mark :=
  let action := if asyncMode then Mark.thenJob else Mark.wrap
  let first := if asyncMode then [Mark.inner] else [Mark.wrap,.inner]
  match op with
  | .next => [action,.inner,.observe,action,.recover,.inner,.body,.observe,.report]
  | .raise => first ++ [.observe,action,.recover,.inner,.observe,action,.recover,.inner,
      .body,.observe,.report]
  | .leave => first ++ [.observe,.unwrap,.recover,action,.inner,.observe,.unwrap,.recover,
      action,.inner,.observe,.report]

def Program.order (p : Program) := schedule p.setup.asyncMode p.setup.method

theorem schedule_length (direct : Bool) (k : Method) :
    (schedule direct k).length =
      match k with
      | .next => 9
      | .raise => if direct then 12 else 13
      | .leave => if direct then 13 else 14 := by cases direct <;> cases k <;> rfl

def walk (e : Reactions.Engine World Job) (s : World) : List Mark → Option World
  | [] => if (e.queue s).isEmpty then some s else none
  | k :: rest => do
    let j :: _ := e.queue s | none
    guard (label j = k)
    walk e (← e.handle (e.pop s) j) rest

theorem walk_iff {e : Reactions.Engine World Job} {s t : World} {ks : List Mark} :
    walk e s ks = some t ↔ ∃ jobs, Reactions.Runs e s jobs t ∧ jobs.map label = ks := by
  constructor
  · intro h
    induction ks generalizing s with
    | nil =>
      rw [walk] at h
      cases q : e.queue s with
      | nil =>
        rw [q] at h
        cases h
        exact ⟨[],.idle q,rfl⟩
      | cons j js => rw [q] at h; cases h
    | cons k ks ih =>
      rw [walk] at h
      cases q : e.queue s with
      | nil => rw [q] at h; cases h
      | cons j js =>
        rw [q] at h
        by_cases eq : label j = k
        · subst k
          obtain ⟨_,_,h⟩ := bind_some h
          obtain ⟨_,step,h⟩ := bind_some h
          obtain ⟨jobs,tail,labels⟩ := ih h
          exact ⟨_,.next q step tail,by rw [List.map_cons,labels]⟩
        · have impossible : guard (label j = k) = (none : Option Unit) := by
            unfold guard
            rw [ite_eq_right eq]
            rfl
          obtain ⟨_,checked,_⟩ := bind_some h
          rw [impossible] at checked
          cases checked
  · rintro ⟨jobs,run,rfl⟩
    induction run with
    | idle q => rw [List.map_nil,walk,q]; rfl
    | next q action _ ih =>
      rw [List.map_cons,walk,q]
      have yes (k : Mark) : guard (k = k) = some () := by
        unfold guard
        rw [ite_eq_left rfl]
        rfl
      dsimp only
      rw [yes,action]
      exact ih

end JsProof.Test262.AsyncYieldStar
