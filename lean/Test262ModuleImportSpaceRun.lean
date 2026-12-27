import Test262ModuleImportSpaceAction

/-!
The original caller executes its prefix before requesting the target.
The target graph is closed and passive. When the reaction runs, extend
the disjoint environments with one immutable namespace binding. Every
step must retain that binding. A negative control has to reach its last
assertion before it can count as an observed mismatch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open ModuleNamespace ModuleLive Objects
open ModuleTree (allowed)

def Request.prefixState (r : Request) : Option World := do
  let code := (r.program.pre ++ r.program.body).map Action.project
  let locals ← code.foldlM (introduce r.db r.owner) []
  r.program.pre.foldlM (ModuleNamespace.step r.db r.owner) { locals }

def Request.binding (r : Request) : Location := ⟨r.owner,r.program.param⟩

def Request.enter (r : Request) (before graph : World) : Option World := do
  guard (decide (before.checks = 0) && decide (graph.checks = 0))
  let locals := put (before.locals ++ graph.locals) r.binding (.direct false (some r.space))
  let s : World := { locals, saved := before.saved ++ graph.saved }
  guard (decide (savedAt r.binding s.saved = none))
  return s

def Request.present (r : Request) (s : World) : Bool :=
  match localValue s r.owner r.program.param with
  | some (.ok (.plain v)) => decide (v = r.space)
  | _ => false

theorem entered {r : Request} {before graph s} (ok : r.enter before graph = some s) :
    localValue s r.owner r.program.param = yes (.plain r.space) ∧ s.checks = 0 := by
  unfold Request.enter at ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,free,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  have absent := of_decide_eq_true (allowed free)
  refine ⟨?_,rfl⟩
  unfold localValue
  change savedAt ⟨r.owner,r.program.param⟩ (before.saved ++ graph.saved) = none at absent
  dsimp only [Request.binding]
  rw [absent]
  have got : ModuleLive.get
      (put (before.locals ++ graph.locals) r.binding (.direct false (some r.space))) r.binding =
      some (.value r.space) := by
    unfold ModuleLive.get
    rw [here]
    change localRead _ _ = _
    rw [localRead,here]
    rfl
  exact congrArg (fun a => a >>= fromCore) got

-- Every observation is made in a state where the original namespace
-- is still in scope. Auxiliary descriptor writes cannot replace it.
def next (r : Request) (s : World) : Action → Option (World × Bool)
  | .observe a => do
    let b ← judge r.db r.owner (strict r.goal) s a
    return ({s with checks := s.checks + 1},b)
  | a => do
    let t ← ModuleNamespace.step r.db r.owner s a
    return (t,true)

def execute (r : Request) (s : World) : List Action → Option (World × Bool)
  | [] => do
    guard (r.present s)
    return (s,true)
  | a::rest => do
    guard (r.present s)
    let (t,ok) ← next r s a
    if ok then execute r t rest
    else
      guard rest.isEmpty
      return (t,false)

inductive Checked (r : Request) : World → List Action → World → Prop where
  | done : r.present s = true → Checked r s [] s
  | step : r.present s = true → next r s a = some (mid,true) →
      Checked r mid rest last → Checked r s (a :: rest) last

theorem checked {r s code last} (h : execute r s code = some (last,true)) :
    Checked r s code last := by
  induction code generalizing s with
  | nil =>
    rw [execute] at h
    obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
    cases h
    exact .done (allowed valid)
  | cons a rest ih =>
    rw [execute] at h
    obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨⟨mid,b⟩,step,h⟩ := Assign.bind_some_iff.mp h
    cases b with
    | true => exact .step (allowed valid) step (ih h)
    | false =>
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      cases h

theorem Checked.result {r s code last} (h : Checked r s code last) :
    execute r s code = some (last,true) := by
  induction h with
  | done valid =>
    rw [execute,valid]
    rfl
  | step valid actual _ ih =>
    rw [execute,valid]
    refine Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
    exact Assign.bind_some_iff.mpr ⟨_,actual,ih⟩

theorem Checked.unique {r s code a b} (ha : Checked r s code a) (hb : Checked r s code b) : a = b :=
  congrArg Prod.fst (Option.some.inj (ha.result.symm.trans hb.result))

theorem observed {r s a t} (ok : next r s (.observe a) = some (t,true)) :
    judge r.db r.owner (strict r.goal) s a = some true ∧ t.checks = s.checks + 1 ∧
    t.locals = s.locals ∧ t.saved = s.saved := by
  rw [next] at ok
  obtain ⟨_,h,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨h,rfl,rfl,rfl⟩

end JsProof.Test262.ModuleImportSpace
