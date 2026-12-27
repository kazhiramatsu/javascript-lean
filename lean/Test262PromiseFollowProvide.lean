import Test262PromiseFollowSyntax

/-!
A fresh ordinary receiver is separate from the optional native promise explicitly returned by the constructor. The established executor model fills both callable cells once. A check inside the constructor precedes any invocation of the resulting pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
open Objects (ObjectId)
open GeneratorMeta (key objectProto)
open PromiseBirth (thisBinding)
open PromiseCallable (executeConstructor)

structure Argument where
  world : World
  value : V
  deriving Repr

def Input.eval (h : World) : Input → Argument
  | .absent => ⟨h,.undef⟩
  | .literal x => ⟨h,.primitive x⟩
  | .object =>
    let (id,t) := h.fresh .plain {prototype := some objectProto}
    ⟨t,.object id⟩

structure Setup where
  argument : V
  world : World
  executor : ObjectId
  receiver : ObjectId
  deriving Repr

def setup (h : World) (x : Input) : Setup :=
  let arg := x.eval h
  let (base,h) := arg.world.fresh .plain {prototype := some objectProto}
  let (executor,h) := PromiseCallable.create h .executor
  let (receiver,h) := h.fresh .plain {prototype := some base}
  ⟨arg.value,h,executor,receiver⟩

def Setup.parameters (s : Setup) : List V := [.object s.executor]

structure Ready where
  world : World
  memory : Memory
  object : ObjectId
  native : Option PromiseSurface.Pending
  callbacks : Callbacks
  deriving Repr

def returned (s : Setup) (m : Memory) : Factory → Ready
  | .direct d n => ⟨s.world,m,s.receiver,none,(Factory.direct d n).callbacks⟩
  | .wrapper fs =>
    let p := PromiseSurface.allocate s.world m
    ⟨p.functions.world,p.tasks,p.promise,some p,fs⟩

def provided : Bool :=
  executeConstructor.error.isNone && executeConstructor.state.cells.callable

def early (c : Nat) (f : Factory) : Bool :=
  match f.beforeCheck with
  | none => true
  | some n => decide (c = n)

def finish (s : Setup) (m : Memory) (c : Nat) (f : Factory) : Option Ready := do
  guard provided
  guard (early c f)
  return returned s m f

structure Provided (s : Setup) (m : Memory) (c : Nat) (f : Factory) (r : Ready) : Prop where
  run : PromiseExecutor.Evaluate {} PromiseCallable.provide executeConstructor
  supplied : executeConstructor.state.cells = ⟨.callback,.callback⟩
  once : executeConstructor.state.invoked = [.both .callback .callback]
  valid : executeConstructor.error = none
  before : ∀ n, f.beforeCheck = some n → c = n
  result : returned s m f = r

theorem early_iff (c : Nat) (f : Factory) :
    early c f = true ↔ ∀ n, f.beforeCheck = some n → c = n := by
  unfold early
  cases f.beforeCheck with
  | none => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
  | some n =>
    constructor
    · intro ok j same
      cases same
      exact of_decide_eq_true ok
    · intro all
      exact decide_eq_true (all n rfl)

theorem finish_iff {s m c f r} : finish s m c f = some r ↔ Provided s m c f r := by
  have valid : provided = true := rfl
  have ordinary : (guard true : Option Unit) = some () := rfl
  rw [finish,valid,ordinary]
  change (guard (early c f) : Option Unit).bind (fun _ => some (returned s m f)) = some r ↔ _
  constructor
  · intro ok
    obtain ⟨_,yes,result⟩ := Async.bind_some ok
    obtain ⟨run,good,pair,seen⟩ := PromiseCallable.capability_valid
    exact ⟨run,pair,seen,good,(early_iff ..).mp (GeneratorMeta.guarded yes),Option.some.inj result⟩
  · intro ok
    rw [GeneratorMeta.entrust ((early_iff ..).mpr ok.before),ok.result]
    rfl

theorem ready_callbacks (s : Setup) (m : Memory) (f : Factory) :
    (returned s m f).callbacks = f.callbacks := by cases f <;> rfl

end JsProof.Test262.PromiseFollow
