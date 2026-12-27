import Test262PromiseBirthRules

/-!
The exact guard for access is independent of how the executor saves its parameters. Error precedence, a precise heap on the getter path and an unchanged queue hold for arbitrary requests accepted by the transition rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
open Objects (ObjectId)
open GeneratorMeta (Store)
open PromiseSurface (allocate Pending proto)

variable {strict : Bool} {s : State} {q : Request} {r : Receipt}

theorem Construct.access {id : ObjectId} (run : Construct strict s q r) :
    r.event.accessed = some id ↔
      s.resolve q.site = some (some id) ∧ q.executor.callable = true := by
  cases run with
  | missing target =>
    rw [target]
    exact ⟨fun no => (by cases no),fun bad => (by cases bad.1)⟩
  | bad target _ no =>
    exact ⟨fun bad => (by cases bad),fun bad => (by rw [no] at bad; cases bad.2)⟩
  | abrupt target _ valid _ | entered target _ valid _ =>
    rw [target]
    constructor
    · intro yes
      cases yes
      exact ⟨rfl,valid⟩
    · rintro ⟨same,_⟩
      cases same
      rfl

theorem Construct.rejected (run : Construct strict s q r) :
    r.event.failure = some .typeError ↔
      s.resolve q.site = some none ∨ q.executor.callable = false := by
  cases run with
  | missing target => exact ⟨fun _ => .inl target,fun _ => rfl⟩
  | bad _ _ no => exact ⟨fun _ => .inr no,fun _ => rfl⟩
  | abrupt target _ valid _ | entered target _ valid _ =>
    rw [target,valid]
    exact ⟨fun bad => (by cases bad),fun alt => (by rcases alt with h | h <;> cases h)⟩

theorem Construct.early (run : Construct strict s q r) (bad : r.event.failure = some .typeError) :
    r.after = s ∧ r.event.accessed = none := by
  cases run <;> first | exact ⟨rfl,rfl⟩ | cases bad

theorem Construct.silent (run : Construct strict s q r) :
    r.after.memory.tasks.queue = s.memory.tasks.queue ∧
    r.after.memory.tasks.unhandled = s.memory.tasks.unhandled ∧
    r.after.memory.claimed = s.memory.claimed := by
  cases run <;> exact ⟨rfl,rfl,rfl⟩

theorem Construct.issued (run : Construct strict s q r) :
    r.after.memory = if r.event.failure.isSome then s.memory else s.memory.allocate := by
  cases run <;> rfl

theorem Construct.normally (run : Construct strict s q r) (ok : r.event.failure = none) :
    ∃ id h p, s.resolve q.site = some (some id) ∧ s.Read id (.normal (.object proto),h) ∧
      p = allocate (s.heapAfter h) s.memory ∧ r.after.live = some p.promise ∧
      r.after.memory = p.tasks ∧ r.after.world = p.functions.world ∧
      r.event = .executed id p (frame strict p) ∧
      r.capture = (frame strict p).execute q.executor := by
  cases run with
  | entered target _ _ hit => exact ⟨_,_,_,target,hit,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ => cases ok

theorem Construct.exception (run : Construct strict s q r) (ok : r.event.failure = some .testError) :
    ∃ id err, s.Read id (.throwValue (.object err),r.after.world.heap) ∧
      r.event = .abrupt id err ∧ r.after.memory = s.memory ∧ r.after.live = s.live := by
  cases run with
  | abrupt _ _ _ hit => exact ⟨_,_,hit,rfl,rfl,rfl⟩
  | _ => cases ok

theorem parameters (strict : Bool) (h : World) (m : Memory) :
    let p := allocate h m
    let f := frame strict p
    f.receiver = thisBinding strict ∧ f.arguments.length = 2 ∧
    f.argument false ≠ f.argument true ∧ p.tasks.tasks.lookup p.cap.dest = some (.pending []) ∧
    ∀ second, f.argument second = .object (p.functions.select second) ∧
      PromiseCallable.Resident p.functions.world (p.functions.select second) (.resolving second) := by
  have ok := PromiseSurface.separate h m
  refine ⟨rfl,rfl,fun e => ok.2.2.1 (Objects.Value.object.inj e),ok.2.2.2.2,?_⟩
  intro second
  let first := (h.fresh .plain {prototype := some proto}).2
  exact ⟨(by cases second <;> rfl),PromiseCallable.selected first .resolving second⟩

theorem before_poison (strict : Bool) (exec : Executor) (invalid : exec.callable = false) :
    Construct strict poisoned ⟨.bound,exec⟩ {after := poisoned,event := .bad bound} :=
  .bad rfl rfl invalid

theorem enters_poison (strict : Bool) (exec : Executor) (valid : exec.callable = true) :
    let heap := poisoned.world.heap
    let error := heap.allocate {prototype := some GeneratorMeta.objectProto}
    Construct strict poisoned ⟨.bound,exec⟩ (failAccess poisoned bound error.1 error.2) :=
  .abrupt rfl rfl valid (Objects.get_iff.mpr installed.2.2.2.2.2)

end JsProof.Test262.PromiseBirth
