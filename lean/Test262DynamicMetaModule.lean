import Test262DynamicMetaRead

/-!
The closed Module has a single lexical const. Reuse the live Module link and instantiation skeleton and extend its immutable slot with a native promise reference. Two reads of that reference select the actual Promise.resolve argument and the actual catch receiver. The final notification is a later job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open ModuleLive (Env slot Location)
open Objects.Assign (bind_some_iff)

structure Entry where
  owner : String
  body : Program

-- Only an instantiation skeleton. In particular, the literal below
-- never executes. The real initializer is evaluated by issue.
def projection (u : Entry) : ModuleLive.UnitSource :=
  ⟨u.owner,[.declaration u.body.promise (.lexical true (.literal .undef))]⟩

structure World where
  slots : Env
  binding : Option (Location × Nat) := none
  current : Option Pending := none
  deriving Repr

def World.start (env : Env) : World := {slots := env}

def install (w : World) (key : Location) (v : Pending) : World :=
  {w with binding := some (key,0),current := some v}

def stored (w : World) (key : Location) : Option Nat := do
  let (atKey,id) ← w.binding
  guard (atKey = key)
  pure id

def initializeConst (w : World) (loc : Location) : Option World := do
  guard (w.binding.isNone && w.current.isNone)
  let .direct false none ← slot loc w.slots | none
  let t ← issue loc.owner
  pure (install w loc t)

def sync (owner : String) (w : World) (body : Program) : Option World := do
  let key : Location := ⟨owner,body.promise⟩
  let t ← initializeConst w key
  let p ← stored t key
  let s ← t.current
  let q ← DynamicNativePromise.resolve s.tasks p
  guard (p = q)
  guard (← condition s.store owner)
  let ref ← stored t key
  guard (ref = 0)
  pure {t with current := some {s with tasks := ← attach s.tasks}}

def model : ModuleEffects.Model Entry Program World :=
  ⟨projection,fun u => [u.body],World.start,fun _ => sync⟩

def active (w : World) (u : Entry) :=
  install w ⟨u.owner,u.body.promise⟩ ⟨failed u.owner,listening⟩

theorem stored_here (w : World) (key : Location) (s : Pending) :
    stored (install w key s) key = some 0 := by
  unfold stored install
  dsimp only
  refine bind_some_iff.mpr ⟨_,rfl,?_⟩
  exact bind_some_iff.mpr ⟨(),by unfold guard;rw [ite_eq_left rfl];rfl,rfl⟩

theorem single (w : World) (key : Location) (s : Pending) (other : Location) :
    initializeConst (install w key s) other = none := rfl

theorem tdz {w : World} {loc t} (ok : initializeConst w loc = some t) :
    slot loc w.slots = some (.direct false none) ∧
    ModuleLive.localRead w.slots loc = some (.raised .reference) := by
  unfold initializeConst at ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨item,lookup,ok⟩ := bind_some_iff.mp ok
  cases item with
  | indirect => cases ok
  | direct writable val =>
    cases writable <;> cases val <;> try cases ok
    exact ⟨lookup,bind_some_iff.mpr ⟨_,lookup,rfl⟩⟩

theorem executes {env : Env} {u : Entry}
    (ready : slot ⟨u.owner,u.body.promise⟩ env = some (.direct false none)) :
    sync u.owner (.start env) u.body = some (active (.start env) u) := by
  let key : Location := ⟨u.owner,u.body.promise⟩
  let first := pending u.owner
  have begin_ : initializeConst (.start env) key = some (install (.start env) key first) := by
    unfold initializeConst
    exact bind_some_iff.mpr ⟨(),rfl,bind_some_iff.mpr ⟨_,ready,
      bind_some_iff.mpr ⟨_,(created u.owner).reply,rfl⟩⟩⟩
  unfold sync
  dsimp only
  refine bind_some_iff.mpr ⟨_,begin_,?_⟩
  refine bind_some_iff.mpr ⟨_,stored_here _ _ _,?_⟩
  refine bind_some_iff.mpr ⟨first,rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,(created u.owner).intrinsic.reuses,?_⟩
  refine bind_some_iff.mpr ⟨(),rfl,?_⟩
  refine bind_some_iff.mpr ⟨true,selected _,?_⟩
  refine bind_some_iff.mpr ⟨(),rfl,?_⟩
  exact bind_some_iff.mpr ⟨_,stored_here _ _ _,rfl⟩

end JsProof.Test262.DynamicMeta
