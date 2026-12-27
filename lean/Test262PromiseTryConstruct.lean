import Test262PromiseTryChains

/-!
Preparation allocates the Promise and, for the subclass, saves the constructor's executor and increments the counter before the callback. The projection to the existing native invocation is proved in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open AsyncPromiseTry (Family Invocation Performed)
open PromiseMethod (World Pair)
open Values (Number)

def allocated (s : State) (owner : Family) : State :=
  {s.log (.allocated owner s.world.tasks.fresh) with world := s.world.allocate}

def expose (s : State) (executor : Executor) : State :=
  let t := (s.log (.saved executor)).log (.increment (s.count+1))
  {t with saved := some executor, count := s.count+1}

def prepare (s : State) (owner : Family) : State :=
  let t := allocated s owner
  match owner with
  | .base => t
  | .sub => expose t ⟨s.world.fresh⟩

theorem prepared_world (s : State) (k : Family) :
    (prepare s k).world = s.world.allocate := by cases k <;> rfl

def after (s : State) (k : Family) (w : World) : State :=
  let t := ((prepare s k).log .callback).log (.returned s.world.tasks.fresh)
  {t with world := w}

def emptyCallback := AsyncPromiseTry.Body.exit false Async.undef

def build (s : State) (k : Family) : Option Built := do
  let cap := s.world.fresh
  let ready := prepare s k
  let (r,t) := AsyncPromiseTry.call ready.world [] emptyCallback
  let u ← t.attempt cap r
  return ⟨⟨cap,k,Async.undef,[],r⟩,after s k u⟩

variable {s : State} {k : Family} {b : Built}

structure Constructed (s : State) (k : Family) (b : Built) : Prop where
  tried : Performed s.world k [] emptyCallback b.actual b.state.world
  projection : b.state = after s k b.state.world

theorem build_iff : build s k = some b ↔ Constructed s k b := by
  unfold build
  dsimp only
  rw [prepared_world]
  constructor
  · intro h
    obtain ⟨u,step,h⟩ := Async.bind_some h
    cases h
    exact ⟨⟨_,rfl,rfl,rfl,rfl,rfl,step⟩,rfl⟩
  · rintro ⟨⟨t,called,cap,family,receiver,args,step⟩,projection⟩
    rw [called]
    dsimp only
    rw [← cap,step]
    change some _ = some _
    apply congrArg some
    cases b with
    | mk actual state =>
      cases actual
      dsimp only at cap family receiver args projection ⊢
      rw [family,receiver,args]
      exact congrArg (Built.mk _) projection.symm

theorem Constructed.output (done : Constructed s k b) :
    b.actual.cap = s.world.fresh ∧ b.actual.family = k ∧
    b.actual.returned = Async.unitResult := by
  obtain ⟨⟨_,call,cap,owner,_⟩,_⟩ := done
  exact ⟨cap,owner,(congrArg Prod.fst call).symm⟩

theorem Constructed.direct (done : Constructed s .base b) :
    b.state.trace = s.trace ++ [.allocated .base s.world.tasks.fresh,.callback,
      .returned s.world.tasks.fresh] ∧ b.state.saved = s.saved ∧ b.state.count = s.count := by
  rw [done.projection]
  refine ⟨?_,rfl,rfl⟩
  change ((s.trace ++ [_]) ++ [_]) ++ [_] = _
  rw [List.append_assoc,List.append_assoc]
  rfl

theorem Constructed.derived (done : Constructed s .sub b) (bound : s.count < 2^53) :
    b.state.trace = s.trace ++ [.allocated .sub s.world.tasks.fresh,.saved ⟨s.world.fresh⟩,
      .increment (s.count+1),.callback,.returned s.world.tasks.fresh] ∧
    b.state.saved = some ⟨s.world.fresh⟩ ∧ b.state.count = s.count+1 ∧
    (Number.ofNat b.state.count).finiteUnits = some (false,(s.count+1)*2^1074) := by
  rw [done.projection]
  refine ⟨?_,rfl,rfl,Number.natural_exact bound⟩
  change ((((s.trace ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_] = _
  rw [List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem Constructed.immediate (done : Constructed s k b)
    (fresh : s.world.claimed.contains s.world.nextPair = false) (clean : s.world.methods = []) :
    b.state.world.tasks.lookup s.world.tasks.fresh = some (.settled Async.unitResult) ∧
      b.state.world.tasks.queue = s.world.tasks.queue := by
  have ready : b.actual.returned.supported = true := by rw [done.output.2.2]; rfl
  obtain ⟨value,queue,_⟩ := done.tried.immediate fresh clean ready
  rw [done.output.1,done.output.2.2] at value
  exact ⟨value,queue⟩

end JsProof.Test262.PromiseTry
