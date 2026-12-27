import Test262DynamicUpdateLink

/-!
The first module installs an arrow while the exported var still contains undefined. Executing the initializer writes the captured slot. The separate anonymous default function starts the second request only when called. Its handle is checked by resolving the live default export.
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

structure First where
  fn : Installed
  locals : Env
  deriving Repr

def assignment (p : Provider) : Cmd :=
  .declaration p.field (.variable (some (.literal p.initial)))

def beginProvider (p : Provider) : Option First := do
  let env ← link p.code
  guard (decide (slot p.address env = some (.direct true (some undef))))
  guard (decide (ModuleLive.lookup p.db p.name p.field = some (.found p.address)))
  let fn ← install ModuleGlobal.standard p.name p.property p.field p.parameter
  let locals ← ModuleLive.step p.db p.name env (assignment p)
  guard (decide (member p.db locals "default" (.space p.name) = some (.value p.handle)))
  return ⟨fn,locals⟩

structure Ready (p : Provider) (s : First) : Prop where
  setup : ∃ env, Linked p.code env ∧
    slot p.address env = some (.direct true (some undef)) ∧
    install ModuleGlobal.standard p.name p.property p.field p.parameter = some s.fn ∧
    ModuleLive.step p.db p.name env (assignment p) = some s.locals
  located : ModuleLive.lookup p.db p.name p.field = some (.found p.address)
  receiver : s.fn.name = p.property
  target : s.fn.fn.target = p.address
  distinct : p.field ≠ p.parameter
  value : slot p.address s.locals = some (.direct true (some (.scalar p.initial)))
  method : member p.db s.locals "default" (.space p.name) = some (.value p.handle)

theorem written {p env locals} (initial : slot (Provider.address p) env =
    some (.direct true (some undef)))
    (step : ModuleLive.step p.db p.name env (assignment p) = some locals) :
    slot p.address locals = some (.direct true (some (.scalar p.initial))) := by
  have write : setValue env p.address (.scalar p.initial) =
      some (.value (.scalar p.initial),put env p.address (.direct true (some (.scalar p.initial)))) := by
    rw [setValue,initial]; rfl
  have done : ModuleLive.step p.db p.name env (assignment p) =
      some (put env p.address (.direct true (some (.scalar p.initial)))) := by
    change normal (setValue env p.address (.scalar p.initial)) = _
    rw [write];rfl
  cases Option.some.inj (step.symm.trans done)
  exact here _ _ _

theorem begun {p s} (ok : beginProvider p = some s) : Ready p s := by
  unfold beginProvider at ok
  obtain ⟨env,start,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,initial,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,target,ok⟩ := bind_some_iff.mp ok
  obtain ⟨fn,setup,ok⟩ := bind_some_iff.mp ok
  obtain ⟨locals,step,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,method,ok⟩ := bind_some_iff.mp ok
  cases ok
  have cell := of_decide_eq_true (guard_ok initial)
  obtain ⟨_,_,distinct,definition⟩ := captured setup
  subst fn
  exact ⟨⟨_,linked start,cell,setup,step⟩,of_decide_eq_true (guard_ok target),rfl,rfl,
    distinct,written cell step,of_decide_eq_true (guard_ok method)⟩

theorem Ready.access {p s} (h : Ready p s) :
    member p.db s.locals p.field (.space p.name) = some (.value (.scalar p.initial)) :=
  read_direct h.located h.value

-- Calling the anonymous default function executes exactly its return
-- expression. No task for this request is created by the declaration.
def enter (p : Provider) (s : First) (b : DynamicActive.Batch) : Option (Nat × DynamicActive.Batch) := do
  let .value fn ← member p.db s.locals "default" (.space p.name) | none
  guard (decide (fn = p.handle))
  DynamicActive.capability (.literal p.path) ⟨false,false⟩ b

theorem Ready.called {p s} (h : Ready p s) (b : DynamicActive.Batch) :
    enter p s b = some (DynamicActive.submit (.literal p.path) b) := by
  unfold enter
  refine bind_some_iff.mpr ⟨_,h.method,?_⟩
  dsimp only
  rw [decide_eq_true (show p.handle = p.handle from rfl)]
  exact bind_some_iff.mpr ⟨(),rfl,DynamicActive.dispatched _ _ _⟩

end JsProof.Test262.DynamicUpdate
