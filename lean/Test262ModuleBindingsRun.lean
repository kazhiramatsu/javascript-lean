import Test262ModuleBindingsWrite

/-!
Run the exact dependency order in a single shared world. Every
observation reads the current environment and every array reference is
resolved at the use site. A missing name and an uninitialized lexical
binding cannot be conflated by typeof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive

def score : Cmd → Nat
  | .observe .. | .throws .. => 1
  | _ => 0

def core (db : Modules.Table) (m : String) (s : World) (cmd : Cmd) : Option World := do
  if let .throws .reference (.read (.name x)) := cmd then
    if s.missing ⟨m,x⟩ then
      return {s with events := .reference x :: s.events, checks := s.checks + 1}
  guard (s.observes m cmd)
  let env ← ModuleLive.step db m s.env cmd
  return {s with env, checks := s.checks + score cmd}

def step (db : Modules.Table) (m : String) (s : World) : Action → Option World
  | .core cmd => core db m s cmd
  | .log x => allocate s ⟨m,x⟩
  | .capture x _ a => capture s m x a
  | .read x i d => read s ⟨m,x⟩ i d
  | .inspect x => do
    let .value _ ← typeOf s ⟨m,x⟩ | none
    return s
  | .again x => do
    let k : Location := ⟨m,x⟩
    guard (decide (slot k s.env = some (.direct true (some undef))))
    return {s with events := .repeated k :: s.events}
  | .ownKey x => do
    let env ← ModuleLive.step db m s.env (Action.ownKey x).project
    return {s with env, events := .membership x :: s.events}
  | .callable x flavor => do
    let k : Location := ⟨m,x⟩
    guard (decide (ModuleLive.get s.env k = some (.value (.callable k x flavor.body))))
    return {s with events := .declare k flavor :: s.events}
  | .field x name v => attach s ⟨m,x⟩ name v

def model : ModuleEffects.Model Program Action World :=
  ⟨Program.project,Program.code,fun env => {env},step⟩

theorem repeated {db m s x t} (ok : step db m s (.again x) = some t) :
    slot ⟨m,x⟩ s.env = some (.direct true (some undef)) ∧ t.env = s.env := by
  rw [step] at ok
  obtain ⟨_,old,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨of_decide_eq_true (ModuleTree.allowed old),rfl⟩

theorem hoisted {db m s x kind t} (ok : step db m s (.callable x kind) = some t) :
    ModuleLive.get s.env ⟨m,x⟩ = some (.value (.callable ⟨m,x⟩ x kind.body)) ∧
    t.env = s.env := by
  rw [step] at ok
  obtain ⟨_,actual,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨of_decide_eq_true (ModuleTree.allowed actual),rfl⟩

theorem membership {db m s x t} (ok : step db m s (.ownKey x) = some t) :
    initializeValue s.env ⟨m,"*default*"⟩ (.scalar (.flag true)) = some t.env := by
  rw [step] at ok
  obtain ⟨env,actual,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  change initializeValue s.env _ (.scalar (.flag x.own)) = some env at actual
  rw [x.present] at actual
  exact actual

theorem unique {us entry a b}
    (x : ModuleEffects.Evaluated model us entry a)
    (y : ModuleEffects.Evaluated model us entry b) : a = b :=
  ModuleEffects.Evaluated.unique model x y

end JsProof.Test262.ModuleBindings
