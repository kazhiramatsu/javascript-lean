import FlowTlaExpression
import Test262TlaRun

/-! Abrupt results skip the continuation. A local scope exits on either
outcome and a finalizer runs after the handler's scope has exited. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

abbrev Meaning := World → ModuleAwait.Answer

def Models (x : Action) (f : Meaning) := ∀ s, effect x s = f s

def proceed (x : Action) (k : V → Action) : Action :=
  x.bind fun
  | .fulfilled v => k v
  | .rejected e => .done (.rejected e)

def leave (name : Option String) (x : Action) : Action :=
  x.bind fun result =>
    if name.isSome then (change World.exit).bind fun _ => .done result
    else .done result

def recover (name : Option String) (h : Action) (r : Outcome) : Action :=
  match name,r with
  | some x,.rejected v => .read fun w => .write (w.enter x (some v)) (leave (some x) h)
  | _,_ => .done r

def protect (x : Action) (name : Option String) (handler finalizer : Action) : Action :=
  x.bind fun r => (recover name handler r).bind fun prior =>
    finalizer.bind fun last => .done (ModuleAwait.finishFinally prior last)

variable {x y z : Action} {f g h : Meaning}

theorem Models.trace {s t : World} {r : Outcome} (hx : Models x f) :
    Flow.VM.Trace expansion (Flow.VM.start x s) (Flow.VM.start (.done r) t) ↔
      f s = some (r,t) := by rw [Flow.Linear.trace_iff,hx]

theorem Models.proceed {k : V → Action} {body : V → Meaning}
    (hx : Models x f) (hk : ∀ v, Models (k v) (body v)) :
    Models (proceed x k) (fun s => ModuleAwait.proceed (f s) body) := by
  intro s
  dsimp only
  rw [TlaComposition.proceed,sequence,hx,ModuleAwait.proceed]
  rcases f s with _|⟨⟨v⟩|⟨e⟩,t⟩
  · rfl
  · exact hk v t
  · rfl

theorem Models.leave (hx : Models x f) (name : Option String) :
    Models (leave name x) (fun s => ModuleAwait.scopeExit name (f s)) := by
  intro s
  dsimp only
  rw [TlaComposition.leave,sequence,hx,ModuleAwait.scopeExit]
  cases f s with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases name.isSome with
    | false => rfl
    | true =>
      rw [ite_eq_left (Eq.refl true),Flow.Linear.resume,change,Flow.Linear.update_eq]; rfl

theorem Models.recover (hx : Models x f) (name : Option String) (r : Outcome) :
    Models (recover name x r) (ModuleAwait.recover name f r) := by
  intro s
  cases name with
  | none => cases r <;> rfl
  | some n =>
    cases r with
    | fulfilled => rfl
    | rejected e => exact hx.leave (some n) (s.enter n (some e))

theorem Models.protect (hx : Models x f) (name : Option String) (hy : Models y g) (hz : Models z h) :
    Models (protect x name y z) (fun s => ModuleAwait.protect (f s) name g h) := by
  intro s
  dsimp only
  rw [TlaComposition.protect,sequence,hx,ModuleAwait.protect]
  cases f s with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,hy.recover name p.1]
    cases ModuleAwait.recover name g p.1 p.2 with
    | none => rfl
    | some q =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence,hz]
      cases h q.2 <;> rfl

theorem skipped {s t : World} {v : V} (err : Flow.Runs machine x s (.rejected v) t)
    (k : V → Action) :
    Flow.Runs machine (proceed x k) s (.rejected v) t :=
  Flow.Runs.bind_iff.mpr ⟨_,_,err,.done⟩

theorem guarded {s t u last : World} {a b r : Outcome} {name : Option String}
    (main : Flow.Runs machine x s a t) (recovered : Flow.Runs machine (recover name y a) t b u)
    (done : Flow.Runs machine z u r last) :
    Flow.Runs machine (protect x name y z) s (ModuleAwait.finishFinally b r) last :=
  Flow.Runs.bind_iff.mpr ⟨_,_,main,Flow.Runs.bind_iff.mpr ⟨_,_,recovered,
    Flow.Runs.bind_iff.mpr ⟨_,_,done,.done⟩⟩⟩

end JsProof.Test262.TlaComposition
