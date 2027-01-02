import FlowLinearPort

/-! Inline a request handler built only out of local operations on
a substore. Each request still runs the handler before resuming its
continuation. Both plans have identical final state and result. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Port
variable {S W Q R A : Type} {l : Projection S W} {f : Q → Code S R}
  {x : Plan W Q R A} {a : A} {r : R} {s t : W}

def resolve (l : Projection S W) (f : Q → Code S R) : Plan W Q R A → Code W A
  | .done x => .done x
  | .blocked why => .blocked why
  | .read k => .read fun w => resolve l f (k w)
  | .write w y => .write w (resolve l f y)
  | .request q k => (l.lift id (f q)).bind fun v => resolve l f (k v)

theorem response {q : Q} :
    Runs machine (l.lift id (f q)) s r t ↔
    Runs (plain (expand l f)) (expand l f q) s r t := by
  rw [expand,runs,Linear.runs_iff,lift_eq]
  cases ok : effect (f q) (l.view s) with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨result,next⟩ := pair
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨eq,rfl⟩; exact ⟨next,congrArg some (Prod.ext eq rfl),rfl⟩
    · rintro ⟨_,ok,rfl⟩; cases ok;exact ⟨rfl,rfl⟩

theorem resolve_iff :
    Runs machine (resolve l f x) s a t ↔ Runs (plain (expand l f)) x s a t := by
  induction x generalizing s with
  | done => rw [resolve,Runs.done_iff,Runs.done_iff]
  | blocked => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | read k ih => rw [resolve,Runs.read_iff,Runs.read_iff,ih]
  | write w y ih => rw [resolve,Runs.write_iff,Runs.write_iff,ih]
  | request q k ih =>
    rw [resolve,Runs.bind_iff,Runs.request_iff]
    exact ⟨fun ⟨v,u,h,next⟩ => ⟨trivial,v,u,response.mp h,(ih v).mp next⟩,
      fun ⟨_,v,u,h,next⟩ => ⟨v,u,response.mpr h,(ih v).mpr next⟩⟩

theorem resolve_trace :
    VM.Trace expansion (VM.start (resolve l f x) s) (VM.start (.done a) t) ↔
    VM.Trace (expand l f) (VM.start x s) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff]
  exact resolve_iff

end JsProof.Flow.Linear.Port
