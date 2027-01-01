import FlowLinear

/-! Execute a linear subprogram in a component of a larger machine.
    Every write updates that component on the current heap. A nested
    invocation returns the entire inner state including abrupt effects,
    then restores the caller's previous scratch space. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear

structure Cell (W S : Type) where
  get : W → S
  put : W → S → W
  readBack : ∀ w s, get (put w s) = s
  untouched : ∀ w, put w (get w) = w
  overwrite : ∀ w s t, put (put w s) t = put w t

variable {W S A : Type}

def emit (step : S → A × S) : Code S A :=
  .read fun s =>
    let r := step s
    .write r.2 (.done r.1)

theorem emit_effect (step : S → A × S) (s : S) :
    effect (emit step) s = some (step s) := rfl

def Cell.left : Cell (S × W) S where
  get := Prod.fst
  put pair val := (val,pair.2)
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def Cell.right : Cell (W × S) S where
  get := Prod.snd
  put pair val := (pair.1,val)
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def Cell.embed (c : Cell W S) : Code S A → Code W A
  | .done x => .done x
  | .blocked why => .blocked why
  | .read k => .read fun w => c.embed (k (c.get w))
  | .write s next => .read fun w => .write (c.put w s) (c.embed next)
  | .request q _ => nomatch q

theorem Cell.embedded (c : Cell W S) (x : Code S A) (w : W) :
    effect (c.embed x) w = (effect x (c.get w)).map (fun r => (r.1,c.put w r.2)) := by
  induction x generalizing w with
  | done a => rw [embed,effect,effect,Option.map_some,c.untouched]
  | blocked => rfl
  | read k ih => exact ih (c.get w) w
  | write s x ih =>
    rw [embed,effect,effect,ih,c.readBack,effect]
    cases effect x s with
    | none => rfl
    | some r => rw [Option.map_some,Option.map_some,c.overwrite]
  | request q _ => exact nomatch q

def Cell.nested (c : Cell W S) (start : S) (x : Code S A) : Code W (A × S) :=
  .read fun saved =>
    .write (c.put saved start) ((c.embed x).bind fun a =>
      .read fun current => .write saved (.done (a,c.get current)))

theorem Cell.returned (c : Cell W S) (start : S) (x : Code S A) (w : W) :
    effect (c.nested start x) w = (effect x start).map (fun result => (result,w)) := by
  rw [nested,effect,effect,sequence,embedded,c.readBack]
  cases effect x start with
  | none => rfl
  | some r =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect,c.readBack]

theorem Cell.frame (c : Cell W S) {w u : W} {p : Code S A} {a : A} :
    Runs machine (c.embed p) w a u ↔
      ∃ t, Runs machine p (c.get w) a t ∧ c.put w t = u := by
  rw [runs_iff,embedded]
  constructor
  · intro ran
    cases seen : effect p (c.get w) with
    | none => rw [seen] at ran; cases ran
    | some r =>
      obtain ⟨x,t⟩ := r
      rw [seen,Option.map_some] at ran
      cases ran
      exact ⟨_,runs_iff.mpr seen,rfl⟩
  · rintro ⟨_,ran,rfl⟩
    rw [runs_iff.mp ran]
    rfl

end JsProof.Flow.Linear
