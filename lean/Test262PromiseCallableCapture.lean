import Test262PromiseCallableAllocation

/-!
The one-element client observes the corresponding position of the arguments passed to then. Promise.all and Promise.any forward the constructor-supplied empty function in the other position. Promise.allSettled allocates a distinct pair around the same AlreadyCalled cell and index. For a native executor both parameters instead share one AlreadyResolved token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World)

def provide : PromiseExecutor.Body :=
  [.invoke (.both .callback .callback)]

def executeConstructor := PromiseExecutor.runBody {} provide

theorem capability_valid : PromiseExecutor.Evaluate {} provide executeConstructor ∧
    executeConstructor.error = none ∧
    executeConstructor.state.cells = ⟨.callback,.callback⟩ ∧
    executeConstructor.state.invoked = [.both .callback .callback] :=
  ⟨PromiseExecutor.runBody_evaluates _ _,rfl,rfl,rfl⟩

structure Element where
  id : ObjectId
  index : Nat
  cell : ObjectId
  deriving Repr

structure Arguments where
  -- None denotes an empty ordinary function supplied by NotPromise.
  fulfilled : Option Element
  rejected : Option Element
  deriving Repr

def Arguments.select (a : Arguments) (reject : Bool) :=
  if reject then a.rejected else a.fulfilled

structure Subscription where
  world : World
  arguments : Arguments
  deriving Repr

def subscribe (h : World) (index : Nat) : Group → Subscription
  | .all =>
    let (i,t) := create h (.element .all)
    ⟨t,⟨some ⟨i,index,i⟩,none⟩⟩
  | .any =>
    let (i,t) := create h (.element .any)
    ⟨t,⟨none,some ⟨i,index,i⟩⟩⟩
  | .settled _ =>
    let p := createPair h (.element (.settled false)) (.element (.settled true))
    ⟨p.world,⟨some ⟨p.first,index,p.first⟩,some ⟨p.second,index,p.first⟩⟩⟩

theorem then_argument (h : World) (index : Nat) (g : Group) :
    let sub := subscribe h index g
    ∃ e, sub.arguments.select g.reject = some e ∧
      Resident sub.world e.id (.element g) ∧ e.index = index ∧ sub.world.helpers = h.helpers := by
  cases g with
  | all => exact ⟨⟨_,index,_⟩,rfl,created _ _,rfl,rfl⟩
  | any => exact ⟨⟨_,index,_⟩,rfl,created _ _,rfl,rfl⟩
  | settled reject =>
    obtain ⟨_,first,second,_⟩ := two h (.element (.settled false)) (.element (.settled true))
    cases reject with
    | false => exact ⟨⟨_,index,_⟩,rfl,first,rfl,rfl⟩
    | true => exact ⟨⟨_,index,_⟩,rfl,second,rfl,rfl⟩

theorem shared_cell (h : World) (index : Nat) (reject : Bool) :
    let a := (subscribe h index (.settled reject)).arguments
    ∃ left right, a.fulfilled = some left ∧ a.rejected = some right ∧
      left.id ≠ right.id ∧ left.index = right.index ∧ left.cell = right.cell := by
  obtain ⟨ne,_,_,_⟩ := two h (.element (.settled false)) (.element (.settled true))
  exact ⟨⟨_,index,_⟩,⟨_,index,_⟩,rfl,rfl,ne,rfl,rfl⟩

def Element.invoke (e : Element) (called : List ObjectId) : Bool × List ObjectId :=
  if called.contains e.cell then (false,called) else (true,e.cell::called)

theorem Element.once (a b : Element) (same : a.cell = b.cell) (old : List ObjectId) :
    b.invoke (a.invoke old).2 = (false,(a.invoke old).2) := by
  unfold invoke
  rw [same]
  cases present : old.contains b.cell with
  | true => change (if old.contains b.cell then _ else _) = _; rw [present]; rfl
  | false =>
    have yes : (b.cell::old).contains b.cell = true := by
      rw [List.contains_cons,Bool.or_eq_true]
      exact .inl (Nat.beq_refl _)
    change (if (b.cell::old).contains b.cell then _ else _) = _
    rw [yes]
    rfl

structure Native where
  functions : Pair
  capability : PromiseMethod.Pair
  ledger : PromiseMethod.World
  deriving Repr

def allocate (h : World) (w : PromiseMethod.World) : Native :=
  ⟨createPair h (.resolving false) (.resolving true),w.fresh,w.allocate⟩

theorem Native.fresh (h : World) (w : PromiseMethod.World) :
    let delivered := allocate h w
    delivered.functions.first ≠ delivered.functions.second ∧
    delivered.ledger.tasks.lookup delivered.capability.dest = some (.pending []) ∧
    delivered.ledger.tasks.queue = w.tasks.queue ∧
    delivered.ledger.tasks.unhandled = w.tasks.unhandled :=
  ⟨(two h (.resolving false) (.resolving true)).1,w.tasks.allocated,rfl,rfl⟩

theorem Native.once (h : World) (w t : PromiseMethod.World) (first second : Async.Outcome)
    (won : (allocate h w).ledger.attempt (allocate h w).capability first = some t) :
    t.attempt (allocate h w).capability second = some t :=
  PromiseMethod.resolve_once won second

end JsProof.Test262.PromiseCallable
