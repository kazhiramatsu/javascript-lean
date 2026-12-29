import Test262HTMLDDAOperatorsControl

/-! Script declaration instantiation creates the entire sequence
of fresh var bindings before evaluating any initializer. Assertions
observe the state returned by the previous command. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAOperators
open Objects TopLevel
open GeneratorMeta (key)

abbrev Bindings := List (String × Atom)

structure Program where
  vars : Bindings
  checks : List Command
  deriving Repr, Lean.ToExpr

def declare (g : Env) : Bindings → Option Env
  | [] => some g
  | (s,_)::xs => do declare (← g.declare (.script false) (key s) .variable) xs

inductive Declared : Env → Bindings → Env → Prop where
  | done : Declared g [] g
  | more : (∀ strict, g.declare (.script strict) (key s) .variable = some t) →
      Declared t xs u → Declared g ((s,x)::xs) u

theorem declared {g bs u} (ok : declare g bs = some u) : Declared g bs u := by
  induction bs generalizing g with
  | nil => cases ok; exact .done
  | cons b bs ih =>
    obtain ⟨s,x⟩ := b
    rw [declare] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    refine .more ?_ (ih rest)
    intro strict
    rw [(modes g (key s) .undef strict).1]
    exact first

def initializeVars (g : Env) : Bindings → Option Env
  | [] => some g
  | (s,x)::xs => do
    let v ← read g x
    initializeVars (← g.assign (.script false) (key s) v) xs

inductive Initialized : Env → Bindings → Env → Prop where
  | done : Initialized g [] g
  | more : Read g x v → (∀ strict, g.assign (.script strict) (key s) v = some t) →
      Initialized t xs u → Initialized g ((s,x)::xs) u

theorem initialized {g bs u} (ok : initializeVars g bs = some u) : Initialized g bs u := by
  induction bs generalizing g with
  | nil => cases ok; exact .done
  | cons b bs ih =>
    obtain ⟨s,x⟩ := b
    rw [initializeVars] at ok
    obtain ⟨v,got,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,put,tail⟩ := Assign.bind_some_iff.mp rest
    refine .more (resolved got) ?_ (ih tail)
    intro strict
    rw [(modes g (key s) v strict).2.2]
    exact put

def run (g : Env) : List Command → Option Env
  | [] => some g
  | c::cs => do run (← execute g c) cs

inductive Steps : Env → List Command → Env → Prop where
  | done : Steps g [] g
  | more : Executed g c t → Steps t cs u → Steps g (c::cs) u

theorem steps {g cs u} (ok : run g cs = some u) : Steps g cs u := by
  induction cs generalizing g with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (executed hit) (ih rest)

def scriptRun (p : Program) : Option Env := do
  let g ← declare initial p.vars
  let h ← initializeVars g p.vars
  run h p.checks

def check (p : Program) := (scriptRun p).isSome
def Verified (p : Program) := ∃ g h t,
  Declared initial p.vars g ∧ Initialized g p.vars h ∧ Steps h p.checks t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : scriptRun p with
  | none => rw [ran] at ok; cases ok
  | some t =>
    unfold scriptRun at ran
    obtain ⟨g,bound,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨h,start,tail⟩ := Assign.bind_some_iff.mp rest
    exact ⟨g,h,t,declared bound,initialized start,steps tail⟩

end JsProof.Test262.HTMLDDAOperators
