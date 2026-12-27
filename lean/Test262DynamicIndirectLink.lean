import Test262DynamicIndirectExport

/-!
The live module linker selects the internal default binding. The dynamic import expression runs after instantiation and the result is a pending promise. Only the body of the single source can add the nested request. This projected state precedes either promise's observed settlement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open Values
open ModuleLive
open Objects.Assign (bind_some_iff)

def Before (root : Text) (x : Export) (env : Env) :=
  (start root env).cell (key x.name) = some (.regular (.direct true none))

def Phase (root : Text) (x : Export) (env : Env) (s : Extended) :=
  s = start root env ∨ Before root x env ∧ s = finish root x env

theorem advance {root x env s t} (h : Phase root x env s)
    (step : perform x.name s x.nested = some t) : Phase root x env t := by
  cases h with
  | inl beginning =>
    subst s
    exact .inr (reached step)
  | inr finished =>
    rw [finished.2,perform,DynamicActive.dispatched] at step
    let s := finish root x env
    let t' := (DynamicActive.submit (.literal x.nested) s.calls).2
    change bindDefault x.name {s with calls := t'} 2 = some _ at step
    have known : Extended.cell {s with calls := t'} (key x.name) = some (.promise 1) :=
      finish_cell root x env
    rw [bindDefault,known] at step
    cases step

theorem progress {root x env db startState sorted last}
    (run : ModuleEffects.Runs (model root) [x] db startState sorted last)
    (initial : Phase root x env startState) : Phase root x env last := by
  induction run with
  | done => exact initial
  | @next src code before mid _ _ found active _ ih =>
    obtain ⟨u,member,projected,equal⟩ := ModuleEffects.located _ found
    rw [List.mem_singleton] at member
    subst u
    subst src
    subst code
    apply ih
    change ModuleEffects.Steps (model root) db x.name before [x.nested] mid at active
    cases active with
    | next step tail => cases tail; exact advance initial step

def valid (x : Export) (s : Extended) :=
  decide (ModuleLive.lookup x.db x.name "default" = some (.found (key x.name))) &&
  decide (ModuleLive.lookup x.db x.name "then" = some .absent) &&
  decide (s.cell ⟨x.name,namespaceKey⟩ = some (.regular (.direct false (some (.space x.name))))) &&
  decide (s.read x = some (.promise 1))

def link (root : Text) (x : Export) : Option Extended := do
  let s ← execute root x
  guard (valid x s)
  return s

structure Issued (root : Text) (x : Export) (s : Extended) : Prop where
  linked : ModuleEffects.Evaluated (model root) [x] x.name s
  cells : ∃ env, Before root x env ∧ s = finish root x env
  target : ModuleLive.lookup x.db x.name "default" = some (.found (key x.name))
  noThen : ModuleLive.lookup x.db x.name "then" = some .absent
  namespaceObject : s.cell ⟨x.name,namespaceKey⟩ =
    some (.regular (.direct false (some (.space x.name))))
  exported : s.read x = some (.promise 1)

theorem linked {root x s} (ok : link root x = some s) : Issued root x s := by
  unfold link at ok
  obtain ⟨t,ran,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,checks,ok⟩ := bind_some_iff.mp ok
  cases ok
  have passed := DynamicArgument.guard_ok checks
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at passed
  have target := of_decide_eq_true passed.1.1.1
  have exported := of_decide_eq_true passed.2
  have eval : ModuleEffects.Evaluated (model root) [x] x.name s :=
    ModuleEffects.complete_sound _ ran
  refine ⟨eval,?_,target,of_decide_eq_true passed.1.1.2,of_decide_eq_true passed.1.2,exported⟩
  obtain ⟨env,_,_,_,_,_,run⟩ := eval
  cases progress run (env := env) (.inl rfl) with
  | inr done => exact ⟨_,done⟩
  | inl empty =>
    rw [empty,Extended.read,target] at exported
    change Option.map Binding.regular (slot _ env) = some (.promise 1) at exported
    obtain ⟨_,_,wrong⟩ := Objects.Assign.map_some exported
    cases wrong

theorem Issued.pending {root x s} (h : Issued root x s) :
    s.calls.requests = [⟨0,.literal root,root,[]⟩,⟨1,.literal x.nested,x.nested,[]⟩] ∧
    s.calls.tasks.lookup 0 = some (.pending []) ∧
    s.calls.tasks.lookup 1 = some (.pending []) ∧
    s.cell (key x.name) = some (.promise 1) ∧
    Async.Value.same (.promise 0) (.promise 1) = false := by
  obtain ⟨env,_,eq⟩ := h.cells
  rw [eq]
  exact ⟨rfl,rfl,rfl,finish_cell root x env,rfl⟩

end JsProof.Test262.DynamicIndirect
