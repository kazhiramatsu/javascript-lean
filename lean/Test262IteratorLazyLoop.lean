import Test262IteratorLazyRun

/-! The outer for-of threads the heap across lazy helper requests.
The optional inner loop varies only a primitive argument to next.
Each inner body has its own fresh iterator and no escaping result.
All arguments are covered by one argument-independent observation
for that local body, with a separate witness for array enumeration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLazy
open Objects
open IteratorPlan (Apply)
open IteratorTrace (Memory)
open IteratorInputs (Atom)
open IteratorProxyValue (home)

def loop (s : Source) (q : Trial) (h : Memory) : List Apply → Option Memory
  | [] => some h
  | a :: rest => do
    let t ← run s q h a []
    loop s q t rest

inductive Steps (s : Source) (q : Trial) : Memory → List Apply → Memory → Prop where
  | nil : Steps s q h [] h
  | cons : (∀ args, Observed s q h a args t) → Steps s q t rest z → Steps s q h (a::rest) z

theorem steps {s q h qs z} (ok : loop s q h qs = some z) : Steps s q h qs z := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    obtain ⟨t,ran,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (all_arguments ran) (ih tail)

structure Program where
  trial : Trial
  shared : Bool
  actions : List Apply
  inputs : Option (List Atom)
  deriving Repr, Lean.ToExpr

def domain (shared : Bool) : Option (List Atom) → Bool
  | none => true
  | some xs => !shared && (IteratorPass.entries xs).isSome

def Domain (shared : Bool) : Option (List Atom) → Prop
  | none => True
  | some xs => shared = false ∧ ∃ vs, IteratorPass.Enumerated xs vs

theorem enumerated {shared inputs} (ok : domain shared inputs = true) :
    Domain shared inputs := by
  cases inputs with
  | none => trivial
  | some xs =>
    obtain ⟨fresh,nonempty⟩ := Bool.and_eq_true_iff.mp ok
    rw [Bool.not_eq_true'] at fresh
    cases got : IteratorPass.entries xs with
    | none => rw [got] at nonempty; cases nonempty
    | some vs => exact ⟨fresh,vs,IteratorPass.enumerated got⟩

def execute (p : Program) : Option Memory := do
  let (s,h) ← setup home (some p.trial.field) p.shared
  let t ← methods h p.actions
  guard (domain p.shared p.inputs)
  loop s p.trial t p.actions

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ s h t u, Ready home (some p.trial.field) p.shared s h ∧
    Methods h p.actions t ∧ Domain p.shared p.inputs ∧ Steps s p.trial t p.actions u

theorem verified {p} (ok : check p = true) : Verified p := by
  cases eq : execute p with
  | none => rw [check,eq] at ok; cases ok
  | some u =>
    obtain ⟨⟨s,h⟩,init,rest⟩ := Assign.bind_some_iff.mp eq
    obtain ⟨t,allocated,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,tested,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨s,h,t,u,ready init,prepared allocated,enumerated (GeneratorMeta.guarded tested),steps ran⟩

end JsProof.Test262.IteratorLazy
