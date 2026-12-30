import Test262AssignmentVariableFault

/-!
A line terminator separates the async identifier expression from the arrow or ordinary function declaration. The latter is hoisted before name resolution. No continuation after GetValue can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLines
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)

open ObjectBox (State World)
open Objects.Compound (chain)
open Objects.Compound.Env (Record Context Resolves)

inductive Tail where
  | arrow
  | declaration
  deriving Repr, Lean.ToExpr

def scope := Record.frame 0 :: AssignmentVariable.scope

def prepared : Tail → World
  | .arrow => AssignmentVariable.initial
  | .declaration =>
    let (v,h) := ObjectBox.generated AssignmentVariable.initial .undef
    ObjectBox.put h "foo" v

def context (strict : Bool) (x : String) : Context State :=
  {AssignmentVariable.ctx strict x with load := fun h _ => ObjectBox.lookup h x}

def first (strict : Bool) (branch : Tail) (next : World → Option (Outcome State V)) :=
  let h := prepared branch
  let c := context strict "async"
  chain (Objects.Compound.Env.resolve c h scope) fun owner t =>
    chain (Objects.Compound.Env.read c t owner) fun _ u => next u

theorem hoist (strict : Bool) :
    let h := prepared .declaration
    Resolves (context strict "foo") h scope (.normal (some (.frame 0)),h) ∧
    ObjectBox.lookup h "foo" = some (.object AssignmentVariable.initial.nodes.length) ∧
    ObjectBox.callable h AssignmentVariable.initial.nodes.length = true :=
  ⟨Objects.Compound.Env.resolve_iff.mp rfl,rfl,rfl⟩

theorem missing (strict : Bool) (branch : Tail) :
    let h := prepared branch
    Resolves (context strict "async") h scope (.normal none,h) := by
  cases branch <;> exact Objects.Compound.Env.resolve_iff.mp rfl

theorem short (strict : Bool) (branch : Tail) (next) :
    first strict branch next = some (CompoundMissing.thrown (prepared branch)) := by
  unfold first
  dsimp only
  rw [Objects.Compound.Env.resolve_iff.mpr (missing strict branch)]
  rfl

def observed (strict : Bool) (branch : Tail) : Bool :=
  match first strict branch (fun _ => none) with
  | some (.throwValue e,h) => CompoundEnv.referenceMatch h e
  | _ => false

def Caught (strict : Bool) (branch : Tail) : Prop :=
  let h := prepared branch
  (∀ next, first strict branch next = some (CompoundMissing.thrown h)) ∧
    ∃ o, (CompoundEnv.referenceError h).1 = .object h.nodes.length ∧
      h.node h.nodes.length = none ∧
      (CompoundEnv.referenceError h).2.node h.nodes.length = some o ∧
      CompoundEnv.referenceMatch (CompoundEnv.referenceError h).2
        (CompoundEnv.referenceError h).1 = true

theorem caught (strict branch) : Caught strict branch := by
  refine ⟨short strict branch,?_⟩
  cases branch <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem detected (strict branch) : observed strict branch = true ↔ Caught strict branch := by
  refine ⟨fun _ => caught strict branch,?_⟩
  intro ok
  obtain ⟨skipped,_,_,_,_,matched⟩ := ok
  rw [observed,skipped]
  exact matched

end JsProof.Test262.AsyncLines
