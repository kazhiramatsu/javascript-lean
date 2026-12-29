import Test262NumberGlobalsStep

/-!
GlobalDeclarationInstantiation reuses each existing binding before statement evaluation. An ordered flow retains the world for every possible getter and setter implementation. Statements with attempted writes cannot be registered in the two-mode profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberGlobals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Calls Outcome)
open AnnexProperty (allowed permit)

abbrev Program := List Statement

def firstValue (mode : Bool) : V := if mode then str "use strict" else .undef

def execute (mode : Bool) (prev : V) : Program → Option V
  | [] => some prev
  | s::ss => do execute mode (← step mode prev s) ss

inductive Flow (call : Calls Unit) (mode : Bool) : Store → V → Program → V → Store → Prop
  | nil : Flow call mode h prev [] prev h
  | cons : Step call mode h prev s next t → Flow call mode t next ss last u →
      Flow call mode h prev (s::ss) last u

theorem flow_iff :
    Flow call mode initial prev p last u ↔ execute mode prev p = some last ∧ u = initial := by
  induction p generalizing prev with
  | nil =>
    constructor
    · intro done; cases done; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact .nil
  | cons s ss ih =>
    constructor
    · intro done
      cases done with
      | cons first tail =>
        obtain ⟨hit,rfl⟩ := step_iff.mp first
        obtain ⟨rest,endEq⟩ := ih.mp tail
        exact ⟨repack hit rest,endEq⟩
    · rintro ⟨ok,lastEq⟩
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .cons (step_iff.mpr ⟨hit,rfl⟩) (ih.mpr ⟨rest,lastEq⟩)

def Declared (p : Program) :=
  ∀ (s : Statement), s ∈ p → ∀ x : Binding,
    (s = .bare x ∨ ∃ v, s = .initialized x v) →
      LexicalDynamic.declare globalObj (key x.name) false = some globalObj

theorem declared (p : Program) : Declared p := fun _ _ x _ => existing x

def run (mode : Bool) (p : Program) := execute mode (firstValue mode) p

def Runs (mode : Bool) (p : Program) (last : V) :=
  Declared p ∧ ∀ call, Flow call mode initial (firstValue mode) p last initial

def silent : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem run_iff : run mode p = some last ↔ Runs mode p last :=
  ⟨fun ok => ⟨declared _,fun _ => flow_iff.mpr ⟨ok,rfl⟩⟩,
   fun ok => (flow_iff.mp (ok.2 silent)).1⟩

theorem Runs.preserved (done : Runs mode p last)
    (observed : Flow call mode initial (firstValue mode) p value t) :
    value = last ∧ t = initial ∧ ∀ x, Load call t x x.current := by
  obtain ⟨hit,rfl⟩ := flow_iff.mp observed
  exact ⟨Option.some.inj (hit.symm.trans (run_iff.mpr done)),rfl,load call⟩

theorem strict_no_updates (ok : Flow call true initial prev p v t) :
    p.any Statement.writes = false := by
  induction p generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    cases ok with
    | cons first tail =>
      have eq := (step_iff.mp first).2
      cases eq
      rw [List.any_cons,strict_forbids first,ih tail]; rfl

theorem strict_excludes (writes : p.any Statement.writes = true) :
    ¬ Runs true p result := by
  intro ok
  cases (strict_no_updates (ok.2 silent)).symm.trans writes

theorem bare_value (mode : Bool) (x : Binding) :
    Runs mode [.bare x] (firstValue mode) := run_iff.mp rfl

theorem initialized_value (x : Binding) (rhs : Expr) :
    Runs false [.initialized x rhs] .undef := run_iff.mp rfl

theorem assigned_value (x : Target) (rhs : Expr) :
    Runs false [.assign x rhs] rhs.value := run_iff.mp rfl

end JsProof.Test262.NumberGlobals
