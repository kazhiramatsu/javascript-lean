import Test262AssignmentVariableChain

/-!
For x = y with both identifiers unresolvable, evaluating y fails
before any PutValue, even for x = x. An unresolved member base fails
before its RHS. Preserve constructor and instanceof observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
open CompoundEnv (referenceError)
open CompoundMissing (thrown)

def absent (x : String) : Bool :=
  match search initial global (key x) initial.nodes.length with
  | some none => true
  | _ => false

def Fault.fresh : Fault → Bool
  | .rhs x y => absent x && absent y
  | .base name .. => absent name

def Fault.expected : Fault → CompoundMissing.Assertion
  | .rhs .. => .instanceOf
  | .base .. => .constructor none

def Fault.execution (strict : Bool) : Fault → Outcome State V → Prop
  | .rhs x y => Objects.Assignment.Executes (binding strict x (read strict y)) initial
  | .base x k v => Objects.Assignment.Executes (member strict x k (constant v)) initial

def Fault.result (strict : Bool) : Fault → Option (Outcome State V)
  | .rhs x y => Objects.Assignment.run (binding strict x (read strict y)) initial
  | .base x k v => Objects.Assignment.run (member strict x k (constant v)) initial

def Fault.check (strict : Bool) (f : Fault) : Option World := do
  guard f.fresh
  let (.throwValue e,t) ← f.result strict | none
  guard (CompoundMissing.observe t e f.expected)
  return t

def Fault.Passed (strict : Bool) (f : Fault) (t : World) : Prop :=
  f.fresh = true ∧ f.execution strict (thrown initial) ∧ t = (referenceError initial).2 ∧
    CompoundMissing.observe t (referenceError initial).1 f.expected = true

variable {strict : Bool} {x : String} {t : World} {f : Fault}

theorem unresolvable (fresh : absent x = true) :
    Resolves (ctx strict x) initial scope (.normal none,initial) := by
  have gone : search initial global (key x) initial.nodes.length = some none := by
    unfold absent at fresh
    cases hit : search initial global (key x) initial.nodes.length with
    | none => rw [hit] at fresh; cases fresh
    | some result =>
      cases result with
      | none => rfl
      | some => rw [hit] at fresh; cases fresh
  apply Resolves.next (t := initial)
  · rw [Objects.Compound.Env.has,show Key.string (ctx strict x).name = key x from rfl,gone]
    rfl
  · exact .absent

theorem missing_read (fresh : absent x = true) :
    read strict x initial = some (thrown initial) := by
  dsimp only [read]
  rw [resolve_iff.mpr (unresolvable fresh)]
  rfl

theorem missing_receiver (fresh : absent x = true) (k : V) (rhs : Expression State) :
    Objects.Assignment.run (member strict x k rhs) initial = some (thrown initial) := by
  apply Objects.Assignment.run_iff.mpr
  apply Objects.Compound.Flow.thrown
  change Objects.Compound.Property.resolve (receiver strict x) (constant k) initial = _
  rw [Objects.Compound.Property.resolve,receiver,missing_read fresh]
  rfl

theorem missing_rhs {y : String} (unbound : absent x = true) (right : absent y = true) :
    Objects.Assignment.run (binding strict x (read strict y)) initial = some (thrown initial) :=
  Objects.Assignment.Env.before_missing (unresolvable unbound) (missing_read right)

theorem Fault.failure (fresh : f.fresh = true) :
    f.result strict = some (thrown initial) ∧ f.execution strict (thrown initial) := by
  cases f with
  | rhs x y =>
    rw [Fault.fresh,Bool.and_eq_true] at fresh
    have ran := missing_rhs (strict := strict) fresh.1 fresh.2
    exact ⟨ran,Objects.Assignment.run_iff.mp ran⟩
  | base x k v =>
    have ran := missing_receiver (strict := strict) fresh k (constant v)
    exact ⟨ran,Objects.Assignment.run_iff.mp ran⟩

theorem fault_iff : f.check strict = some t ↔ f.Passed strict t := by
  unfold Fault.check
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨result,ran,ok⟩ := unpack ok
    obtain ⟨failure,actual⟩ := Fault.failure (strict := strict) (guarded valid)
    cases Option.some.inj (failure.symm.trans ran)
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨guarded valid,actual,rfl,guarded seen⟩
  · rintro ⟨fresh,_,rfl,seen⟩
    refine repack (x := ()) ?_ (repack (Fault.failure (strict := strict) fresh).1
      (repack (x := ()) ?_ rfl))
    · rw [fresh]; rfl
    · exact show (guard (CompoundMissing.observe _ _ _ = true) : Option Unit) = some () from
        by rw [seen];rfl
end JsProof.Test262.AssignmentVariable
