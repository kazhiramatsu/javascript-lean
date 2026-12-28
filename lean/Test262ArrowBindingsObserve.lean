import Test262ArrowBindingsClosure
import Test262Assert

/-!
Argument expressions are evaluated from left to right on the caller heap.
Each call gets its own bindings. After the call, an optional projection reads
the result heap. Expected primitives are used only by assert.sameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

inductive Argument where
  | natural (n : Nat)
  | undef
  | object (x : Option Nat)
  deriving Repr, Lean.ToExpr

def Argument.eval (h : Store) : Argument → V × Store
  | .natural n => (num n,h)
  | .undef => (.undef,h)
  | .object x =>
    let (i,t) := record h (x.toList.map fun n => (key "x",num n))
    (.object i,t)

def arguments (h : Store) : List Argument → List V × Store
  | [] => ([],h)
  | a::args =>
    let (v,t) := a.eval h
    let (vs,u) := arguments t args
    (v::vs,u)

theorem argument_order (a : Argument) (args : List Argument) (h) :
    (arguments h (a::args)).1 = (a.eval h).1::(arguments (a.eval h).2 args).1 ∧
    (arguments h (a::args)).2 = (arguments (a.eval h).2 args).2 := ⟨rfl,rfl⟩

inductive Projection where
  | direct
  | index (i : Nat)
  | keyField
  deriving Repr, Lean.ToExpr

def Projection.read (h : Store) (v : V) : Projection → Option V
  | .direct => some v
  | .index i => property h v (Objects.Assign.indexKey i)
  | .keyField => property h v (key "key")

structure Call where
  inputs : List Argument
  projection : Projection
  deriving Repr, Lean.ToExpr

inductive Query where
  | typeOf
  | call (invocation : Call)
  deriving Repr, Lean.ToExpr

/-- Every closure in this profile has an internal call operation. An
arrow is not a constructor. No source branch tests constructibility. -/
def Closure.typeOf (_c : Closure) : V := str "function"

def observe (c : Closure) (h : Store) : Query → Option (V × Store)
  | .typeOf => some (c.typeOf,h)
  | .call request => do
    let (vs,t) := arguments h request.inputs
    let (v,u) ← c.invoke t .undef vs
    let x ← request.projection.read u v
    pure (x,u)

inductive Observed (c : Closure) (h : Store) : Query → V → Store → Prop where
  | typeOf : Observed c h .typeOf (str "function") h
  | call {q : Call} : arguments h q.inputs = (vs,t) →
      Called c t vs v u → q.projection.read u v = some x → Observed c h (.call q) x u

theorem observed_iff {c h q x u} :
    observe c h q = some (x,u) ↔ Observed c h q x u := by
  constructor
  · intro ok
    cases q with
    | typeOf => cases Option.some.inj ok; exact .typeOf
    | call req =>
      rw [observe] at ok
      cases args : arguments h req.inputs with
      | mk vs t =>
        rw [args] at ok
        obtain ⟨⟨v,z⟩,run,after⟩ := unpack ok
        obtain ⟨_,read,out⟩ := unpack after
        cases Option.some.inj out
        exact .call args (called_iff.mp run) read
  · intro step
    cases step with
    | typeOf => rfl
    | call args invoke read =>
      rw [observe,args]
      exact repack (called_iff.mpr invoke) (repack read rfl)

structure Probe where
  query : Query
  expected : Datum
  deriving Repr, Lean.ToExpr

def runProbe (c : Closure) (h : Store) (p : Probe) : Option Store := do
  let (.primitive x,u) ← observe c h p.query | none
  guard (Harness.same x p.expected = true)
  pure u

theorem probe_iff {c h p u} :
    runProbe c h p = some u ↔ Observed c h p.query (.primitive p.expected) u := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,seen,after⟩ := unpack ok
    cases v with
    | primitive x =>
      obtain ⟨_,hit,out⟩ := unpack after
      cases Option.some.inj out
      have eq := (Harness.same_iff x p.expected).mp (allowed hit)
      rw [eq] at seen
      exact observed_iff.mp seen
    | _ => cases after
  · intro seen
    refine repack (observed_iff.mpr seen) ?_
    exact repack (permit ((Harness.same_iff p.expected p.expected).mpr rfl)) rfl

def series (c : Closure) (h : Store) : List Probe → Option Store
  | [] => some h
  | q::qs => do series c (← runProbe c h q) qs

inductive Series (c : Closure) : Store → List Probe → Store → Prop where
  | nil : Series c h [] h
  | cons {p : Probe} : Observed c h p.query (.primitive p.expected) t →
      Series c t ps u → Series c h (p::ps) u

theorem series_iff {c h ps u} : series c h ps = some u ↔ Series c h ps u := by
  constructor
  · induction ps generalizing h with
    | nil => intro ok; cases ok; exact .nil
    | cons q qs ih =>
      intro ok
      obtain ⟨t,seen,next⟩ := unpack ok
      exact .cons (probe_iff.mp seen) (ih next)
  · intro step
    induction step with
    | nil => rfl
    | cons seen _ ih => exact repack (probe_iff.mpr seen) ih

theorem Series.coverage {c h ps u} (steps : Series c h ps u) {p} (mem : p ∈ ps) :
    ∃ before after, Observed c before p.query (.primitive p.expected) after := by
  induction steps with
  | nil => cases mem
  | cons seen _ ih =>
    cases mem with
    | head => exact ⟨_,_,seen⟩
    | tail _ more => exact ih more

end JsProof.Test262.ArrowBindings
