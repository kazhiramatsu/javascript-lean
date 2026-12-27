import Test262CompletionFlowEach

/-!
Statement lists stop at the first abrupt exit. Catch receives the
state of the throw. Finally always runs on the resulting state, including
break and continue completions. A normal cleanup retains the preceding
result while an abrupt cleanup replaces it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

def sequence {α : Type} (eval : α → Action) : List α → Action
  | [],s => some (empty,s)
  | x :: xs,s => do
    let (c,t) ← eval x s
    if c.kind = .normal then
      let (r,u) ← sequence eval xs t
      pure (append c r,u)
    else pure (c,t)

inductive Listed {α : Type} (eval : α → Action) :
    List α → State → Completion → State → Prop
  | done : Listed eval [] s empty s
  | exit : eval x s = some (c,t) → c.kind ≠ .normal → Listed eval (x :: xs) s c t
  | step : eval x s = some (c,t) → c.kind = .normal → Listed eval xs t r u →
      Listed eval (x :: xs) s (append c r) u

variable {α : Type} {eval : α → Action} {xs : List α} {s t u : State} {c r : Completion}

theorem Listed.replay (h : Listed eval xs s c t) :
    sequence eval xs s = some (c,t) := by
  induction h with
  | done => rfl
  | exit step halt =>
    rw [sequence]
    refine repack step ?_
    dsimp only
    rw [ite_eq_right halt]
    rfl
  | step first normal _ ih =>
    rw [sequence]
    refine repack first ?_
    dsimp only
    rw [ite_eq_left normal]
    exact repack ih rfl

theorem sequence_iff : sequence eval xs s = some (c,t) ↔ Listed eval xs s c t := by
  refine ⟨?_,Listed.replay⟩
  intro h
  induction xs generalizing s c t with
  | nil => cases h; exact .done
  | cons a rest ih =>
    rw [sequence] at h
    obtain ⟨⟨first,v⟩,step,h⟩ := unpack h
    dsimp only at h
    by_cases normal : first.kind = .normal
    · rw [ite_eq_left normal] at h
      obtain ⟨⟨last,after⟩,tail,h⟩ := unpack h
      cases h
      exact .step step normal (ih tail)
    · rw [ite_eq_right normal] at h
      cases h
      exact .exit step normal

theorem appended {ys : List α} (first : Listed eval xs s c t) (normal : c.kind = .normal)
    (second : Listed eval ys t r u) : Listed eval (xs ++ ys) s (append c r) u := by
  induction first with
  | done => rw [empty_append,List.nil_append]; exact second
  | exit _ stop => exact False.elim (stop normal)
  | @step _ _ a _ _ b _ h ok _ ih =>
    rw [append,ite_eq_left ok,Completion.fill_kind] at normal
    rw [List.cons_append,append_assoc]
    exact .step h ok (ih normal second)

theorem cutShort (first : Listed eval xs s c t) (exit : c.kind ≠ .normal) (ys : List α) :
    Listed eval (xs ++ ys) s c t := by
  induction first with
  | done => exact False.elim (exit rfl)
  | exit step halt => exact .exit step halt
  | step first normal _ ih =>
    rw [append,ite_eq_left normal,Completion.fill_kind] at exit
    exact .step first normal (ih exit)

def protect (body : Action) : Action := fun s => do
  let (c,t) ← body s
  return (c.withUndefined,t)

def selected (test : Condition) (yes no : Action) : Action := fun s => do
  let (b,t) ← test.run s
  protect (if b then yes else no) (t.emit (.choose b))

def handle (body : Action) (handler : Option Action) : Action := fun s => do
  let (c,t) ← body s
  match c.kind,handler with
  | .thrown,some catching =>
    let some why := c.value | none
    catching (t.emit (.caught why))
  | _,_ => pure (c,t)

def finalize (body : Action) (final : Option Action) : Action := fun s => do
  let (c,t) ← body s
  match final with
  | none => pure (c.withUndefined,t)
  | some run =>
    let (r,u) ← run (t.emit .finallyBlock)
    pure (cleanup c r,u)

theorem branch {yes no : Action} {test : Condition} {b : Bool}
    (condition : test.run s = some (b,t))
    (body : (if b then yes else no) (t.emit (.choose b)) = some (c,u)) :
    selected test yes no s = some (⟨c.kind,some c.asValue⟩,u) := by
  rw [selected]
  refine repack condition ?_
  dsimp only
  rw [protect,body]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Completion.hasValue]
  rfl

theorem caught {body catchBlock : Action} {v}
    (failed : body s = some (⟨.thrown,some v⟩,t)) :
    handle body (some catchBlock) s = catchBlock (t.emit (.caught v)) := by
  rw [handle,failed]
  rfl

theorem no_catch {body : Action} (handler : Option Action)
    (run : body s = some (c,t)) (ordinary : c.kind ≠ .thrown) :
    handle body handler s = some (c,t) := by
  rw [handle,run]
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases kind : c.kind <;> first | rfl | exact False.elim (ordinary kind)

theorem cleanup_result {body final : Action}
    (run : body s = some (c,t)) (clean : final (t.emit .finallyBlock) = some (r,u)) :
    finalize body (some final) s = some (cleanup c r,u) := by
  rw [finalize,run]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [clean]
  rfl

end JsProof.Test262.Completions.Flow
