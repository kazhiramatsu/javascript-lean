import Test262DynamicUpdateFirst

/-!
The second module uses a fresh module-local alias for the same global object. Read the captured arrow at that property and pass the current argument. Keep both environments separate. The default initializer of the second module executes after the write. Rereading the first namespace then observes the caller-supplied argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open ModuleLive
open DynamicArgument (guard_ok)
open Objects.Assign (bind_some_iff)

structure Last where
  first : Env
  second : Env
  deriving Repr

def declaring (c : Consumer) : Cmd :=
  .declaration "*default*" (.lexical false (.literal c.exported))

def capture (c : Consumer) (env : Env) :=
  ModuleGlobal.step ModuleGlobal.standard c.db c.name ⟨env,[],0⟩ (.capture c.alias .functionCall)

def receiver (c : Consumer) (w : ModuleGlobal.World) : Option ModuleGlobal.World :=
  ModuleGlobal.access ModuleGlobal.standard c.name w (.alias c.alias)

def consume (s : First) (c : Consumer) : Option Last := do
  let env ← link c.code
  let alias ← capture c env
  let user ← receiver c alias
  let first ← normal (invoke s.fn c.property s.locals c.argument)
  let second ← ModuleLive.step c.db c.name user.locals (declaring c)
  guard (decide (member c.db second "default" (.space c.name) = some (.value (.scalar c.exported))))
  return ⟨first,second⟩

theorem accesses {c alias user} (ok : receiver c alias = some user) :
    ModuleLive.get alias.locals ⟨c.name,c.alias⟩ = some (.value .globalObject) ∧ user = alias := by
  unfold receiver ModuleGlobal.access at ok
  obtain ⟨completion,read,h⟩ := bind_some_iff.mp ok
  cases completion with
  | raised => cases h
  | value val =>
    cases val with
    | callable | scalar | space => cases h
    | globalObject => cases h; exact ⟨read,rfl⟩

structure Applied (p : Provider) (s : First) (c : Consumer) (u : Last) : Prop where
  shared : c.property = p.property
  script : ∃ env alias, Linked c.code env ∧ capture c env = some alias ∧
    ModuleLive.get alias.locals ⟨c.name,c.alias⟩ = some (.value .globalObject) ∧
    receiver c alias = some alias ∧
    ModuleLive.step c.db c.name alias.locals (declaring c) = some u.second
  called : Updated s.fn s.locals c.argument u.first
  old : member p.db s.locals p.field (.space p.name) = some (.value (.scalar p.initial))
  current : member p.db u.first p.field (.space p.name) = some (.value (.scalar c.argument))
  result : member c.db u.second "default" (.space c.name) = some (.value (.scalar c.exported))

theorem applied {p s c u} (ready : Ready p s) (ok : consume s c = some u) :
    Applied p s c u := by
  unfold consume at ok
  obtain ⟨env,start,ok⟩ := bind_some_iff.mp ok
  obtain ⟨alias,capturedAlias,ok⟩ := bind_some_iff.mp ok
  obtain ⟨user,received,ok⟩ := bind_some_iff.mp ok
  obtain ⟨first,call,ok⟩ := bind_some_iff.mp ok
  obtain ⟨second,declared,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,reply,ok⟩ := bind_some_iff.mp ok
  cases ok
  obtain ⟨sameObject,eq⟩ := accesses received
  subst user
  have same : c.property = s.fn.name := by
    by_cases found : c.property = s.fn.name
    · exact found
    rw [misses found] at call
    cases call
  have old : slot s.fn.fn.target s.locals = some (.direct true (some (.scalar p.initial))) := by
    rw [ready.target];exact ready.value
  have loc : ModuleLive.lookup p.db p.name p.field = some (.found s.fn.fn.target) := by
    rw [ready.target];exact ready.located
  obtain ⟨before,write,after⟩ := observed (p := s.fn) loc old c.argument
  rw [same,write.call] at call
  cases call
  exact ⟨same.trans ready.receiver,
    ⟨_,_,linked start,capturedAlias,sameObject,received,declared⟩,
    write,before,after,of_decide_eq_true (guard_ok reply)⟩

theorem Applied.stable {p s c u} (h : Applied p s c u) (ready : Ready p s)
    {loc : Location} (other : loc ≠ p.address) :
    slot loc u.first = slot loc s.locals := by
  apply h.called.unchanged
  rw [ready.target]
  exact other

theorem Applied.distinguishes {p s c u} (h : Applied p s c u) (diff : p.initial ≠ c.argument) :
    member p.db s.locals p.field (.space p.name) ≠ member p.db u.first p.field (.space p.name) := by
  rw [h.old,h.current]
  intro same
  exact diff (V.scalar.inj (Completion.value.inj (Option.some.inj same)))

end JsProof.Test262.DynamicUpdate
