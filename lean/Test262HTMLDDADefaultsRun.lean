import Test262HTMLDDADefaultsCore

/-! Each observation runs in the state left by the actual assignment
or binding. Both strictness choices use the corresponding assignment
reference. Each comparison must establish identity or an exact integer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDADefaults
open Destructuring

def normal (a : Action α) (s : State) : Option (α × State) := do
  let (.ok x,t) ← a.run s | none
  return (x,t)

theorem normal_iff {a : Action α} {s t x} :
    normal a s = some (x,t) ↔ a.run s = some (.ok x,t) := by
  unfold normal
  cases a.run s with
  | none => simp
  | some out =>
    obtain ⟨_|_,_⟩ := out <;> simp

def observe (s : State) : State := {s.push .asserted with checks := s.checks + 1}

theorem observed (s : State) : (checked true).run s = some (.ok (),observe s) := rfl

def step (strict : Bool) (n : Names) (t : Trial) (s : State) : Option State := do
  let (v,u) ← normal (t.evaluate strict n) s
  let (w,y) ← normal (atom (n.value t.expected)) u
  guard (decide (v = w))
  let (c,z) ← normal (readName n.count) (observe y)
  guard (decide (c = .num t.count))
  return observe z

def Observed (strict : Bool) (n : Names) (t : Trial) (s z : State) := ∃ v u y w,
  (t.evaluate strict n).run s = some (.ok v,u) ∧
  (atom (n.value t.expected)).run u = some (.ok v,y) ∧
  (readName n.count).run (observe y) = some (.ok (.num t.count),w) ∧ z = observe w

theorem checked_trial {strict n t s z} (ok : step strict n t s = some z) :
    Observed strict n t s z := by
  unfold step at ok
  obtain ⟨⟨_,_⟩,ran,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,rhs,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨_,same,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,read,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨_,count,eq⟩ := Objects.Assign.bind_some_iff.mp rest
  cases eq
  cases of_decide_eq_true (GeneratorMeta.guarded same)
  rw [of_decide_eq_true (GeneratorMeta.guarded count)] at read
  exact ⟨_,_,_,_,normal_iff.mp ran,normal_iff.mp rhs,normal_iff.mp read,rfl⟩

def run (strict : Bool) (n : Names) (s : State) : List Trial → Option State
  | [] => some s
  | t::ts => do run strict n (← step strict n t s) ts

inductive Steps (strict : Bool) (n : Names) : State → List Trial → State → Prop where
  | done : Steps strict n s [] s
  | more : Observed strict n t s u → Steps strict n u ts z → Steps strict n s (t::ts) z

theorem steps {strict n s ts z} (ok : run strict n s ts = some z) : Steps strict n s ts z := by
  induction ts generalizing s with
  | nil => cases ok; exact .done
  | cons t ts ih =>
    rw [run] at ok
    obtain ⟨_,ran,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (checked_trial ran) (ih tail)

def setup (p : Program) := commands Destructuring.initial (p.names.declarations p.header)
def check (p : Program) : Bool := Id.run do
  let some (_,s) := normal (setup p) p.initial | return false
  return (run false p.names s p.trials).isSome && (run true p.names s p.trials).isSome

def Verified (p : Program) :=
  Objects.Get HTMLDDAGetMethod.getter HTMLDDAGetMethod.initial
    HTMLDDAGetMethod.hostId (GeneratorMeta.key "IsHTMLDDA") (.object HTMLDDAGetMethod.hostId)
    1 (.normal (project branded),HTMLDDAGetMethod.initial) ∧
  ∃ s, (setup p).run p.initial = some (.ok (),s) ∧
    ∀ strict, ∃ z, Steps strict p.names s p.trials z

theorem finished {strict} {p : Program} {s} (ok : (run strict p.names s p.trials).isSome = true) :
    ∃ z, Steps strict p.names s p.trials z := by
  cases ran : run strict p.names s p.trials with
  | none => rw [ran] at ok; cases ok
  | some z => exact ⟨z,steps ran⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : normal (setup p) p.initial with
  | none => rw [ran] at ok; cases ok
  | some pair =>
    obtain ⟨⟨⟩,s⟩ := pair
    rw [ran] at ok
    obtain ⟨loose,strict⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨host_read,s,normal_iff.mp ran,?_⟩
    intro mode
    cases mode
    · exact finished loose
    · exact finished strict

end JsProof.Test262.HTMLDDADefaults
