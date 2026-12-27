import Test262LiveReport
import Test262ModuleJSONExecution

/-!
Closed synchronous graphs with JSON imports. Reuse the source-text
scheduler for evaluation order, and the JSON linker for synthetic
default exports. Compute the assertion count independently of the heap
execution and relate it to the number of completed observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSONCli
open Objects ModuleJSON

def bump (n : Nat) (a : Action) : Nat := if a.observation then n+1 else n

theorem increment {c s t a} (ok : action c s a = some (true,t)) :
    t.checks = bump s.checks a := by
  cases a with
  | same x y =>
    rw [action] at ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    have fields := congrArg World.checks (congrArg Prod.snd (Option.some.inj ok))
    exact fields.symm
  | array p =>
    rw [action] at ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    have fields := congrArg World.checks (congrArg Prod.snd (Option.some.inj ok))
    exact fields.symm
  | verify p k exp =>
    cases k with
    | symbol => contradiction
    | string name =>
      rw [action] at ok
      obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := Assign.bind_some_iff.mp ok
      have fields := congrArg World.checks (congrArg Prod.snd (Option.some.inj ok))
      exact fields.symm
  | write x k d =>
    rw [action] at ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    have fields := congrArg World.checks (congrArg Prod.snd (Option.some.inj ok))
    exact fields.symm
  | save k x =>
    rw [action] at ok
    obtain ⟨v,_,ok⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | space => contradiction
    | data =>
      obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
      have fields := congrArg World.checks (congrArg Prod.snd (Option.some.inj ok))
      exact fields.symm

theorem body_count {c s body t} (ran : Runs c s body t) :
    t.checks = body.foldl bump s.checks := by
  induction ran with
  | nil => rfl
  | cons hit _ ih => rw [List.foldl_cons,ih,increment hit]

def tally (n : Nat) (p : ModuleJSON.Program) := p.steps.foldl bump n

theorem dependencies_count {g s ps t} (ran : Imports g s ps t) :
    t.checks = ps.foldl tally s.checks := by
  induction ran with
  | nil => rfl
  | cons steps _ ih => rw [List.foldl_cons,ih,body_count steps]; rfl

def complete (g : Graph) : Option World := do
  let .ready ← Modules.link g.db g.root.file | none
  let s ← before g
  let last ← execute ⟨g,g.root,none⟩ s g.root.steps
  guard (decide (0 < last.checks))
  return last

structure Execution (g : Graph) (last : World) : Prop where
  linked : Modules.Links g.db g.root.file .ready
  ran : ∃ s, Imports g (start g) g.loaded.deps s ∧ Runs ⟨g,g.root,none⟩ s g.root.steps last
  positive : 0 < last.checks

theorem evaluated {g last} (ok : complete g = some last) : Execution g last := by
  unfold complete at ok
  obtain ⟨status,linked,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | ready =>
    obtain ⟨s,prior,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,steps,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,positive,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨Modules.link_sound linked,⟨s,imports_iff.mp prior,run_iff.mp steps⟩,
      of_decide_eq_true (acceptedGuard positive)⟩
  | _ => contradiction

def count (g : Graph) := tally (g.loaded.deps.foldl tally 0) g.root

theorem Execution.counted {g last} (e : Execution g last) : last.checks = count g := by
  obtain ⟨s,prior,steps⟩ := e.ran
  rw [body_count steps,dependencies_count prior]
  rfl

def project (p : ModuleJSON.Program) : ModuleLive.UnitSource :=
  ⟨p.file,p.imports.map (fun u => .request u.fromModule u.kind)⟩

def schedule (g : Graph) : ModuleLive.Graph :=
  (g.root::g.loaded.deps).map project ++ g.loaded.cache.map (fun d => ⟨d.1,[]⟩)

def names (us : ModuleLive.Graph) := us.map ModuleLive.UnitSource.name

def scripts (us : ModuleLive.Graph) :=
  (names us).filter (fun n => decide (Modules.fileFormat n = some .javascript))

def check (files : List Modules.File) : Bool :=
  (read .plain files >>= complete).isSome

def details (files : List Modules.File) : Option ModuleLive.Detail := do
  let g ← read .plain files
  let us ← ModuleLive.plan (schedule g) g.root.file
  guard (decide (scripts us = g.loaded.deps.map Program.file ++ [g.root.file]))
  return (names us,count g)

def Claim (files : List Modules.File) (result : ModuleLive.Detail) : Prop :=
  (∃ g t, read .plain files = some g ∧ Execution g t) ∧
  ∀ g, read .plain files = some g →
    (∃ us, ModuleLive.Orders (schedule g) [] [.visit g.root.file] us) ∧
    ∀ us t, ModuleLive.Orders (schedule g) [] [.visit g.root.file] us → Execution g t →
      ModuleLive.exactOrder (schedule g) us = true ∧
      scripts us = g.loaded.deps.map Program.file ++ [g.root.file] ∧ (names us,t.checks) = result

theorem claim {files observed} (accepted : check files = true)
    (reported : details files = some observed) : Claim files observed := by
  unfold check at accepted
  have someResult : ∃ t, (read .plain files >>= complete) = some t := by
    cases ok : read .plain files >>= complete with
    | none => rw [ok] at accepted; contradiction
    | some t => exact ⟨t,rfl⟩
  obtain ⟨t,ok⟩ := someResult
  obtain ⟨g,parsed,ok⟩ := Assign.bind_some_iff.mp ok
  refine ⟨⟨g,t,parsed,evaluated ok⟩,?_⟩
  intro graph input
  unfold details at reported
  obtain ⟨other,parsedOther,reported⟩ := Assign.bind_some_iff.mp reported
  rw [input] at parsedOther
  cases parsedOther
  obtain ⟨chosen,plan,reported⟩ := Assign.bind_some_iff.mp reported
  obtain ⟨_,scriptOrder,reported⟩ := Assign.bind_some_iff.mp reported
  obtain ⟨order,exactly⟩ := ModuleLive.plan_ok plan
  refine ⟨⟨chosen,order⟩,?_⟩
  intro us final ordered done
  rw [ordered.unique order,done.counted]
  exact ⟨exactly,of_decide_eq_true (acceptedGuard scriptOrder),Option.some.inj reported⟩

theorem Claim.executed {files observed} (h : Claim files observed) :
    ∃ g us last, Reads .plain files g ∧ Execution g last ∧
      ModuleLive.Orders (schedule g) [] [.visit g.root.file] us ∧
      ModuleLive.exactOrder (schedule g) us = true ∧
      scripts us = g.loaded.deps.map Program.file ++ [g.root.file] ∧
      (names us,last.checks) = observed := by
  obtain ⟨g,t,parsed,ran⟩ := h.1
  obtain ⟨⟨us,order⟩,all⟩ := h.2 g parsed
  exact ⟨g,us,t,read_sound parsed,ran,order,all us t order ran⟩

end JsProof.Test262.ModuleJSONCli
