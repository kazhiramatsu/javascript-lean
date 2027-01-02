import FlowJumpGroupBody
import FlowAnnexIterationPull
import FlowLinearIsolate

/-!
Pull every element, then require an exhausted array iterator. Each
successful pull preserves its array realm, so later pulls can reuse
that same snapshot. A transfer requiring IteratorClose is excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

open ForOf.Sparse (Literal Slots Pull realm elementAt)
open JumpGroup (triple)
variable {o : Objects.Object} {xs : Slots} {prior : Atom} {i : Nat}

def byValue (target : String) (msg : Text) (ls : List String) (value : Objects.Value) : Work :=
  .read fun s => .write {s with value := some value} (JumpRoute.adapt ls (increment target msg))

theorem byValue_eq (target msg ls value) :
    Implements (byValue target msg ls value) (JumpGroup.byValue target msg ls value) :=
  fun s => JumpRoute.adapt_eq (increment_eq target msg) ls {s with value := some value}

def get (o : Objects.Object) (i : Nat) : Code World ForOf.Sparse.Result :=
  (isolate (realm o) (AnnexIteration.pull .direct o i)).bind fun pair => .done pair.1

theorem get_eq {result} (hit : Pull .direct o i (result,realm o)) (s : World) :
    effect (get o i) s = some (result,s) := by
  rw [get,sequence,isolate_eq,trace_iff.mp (AnnexIteration.pull_iff.mpr hit)]
  rfl

def drain (o : Objects.Object) (use : Objects.Value → Work) : Nat → Nat → Atom → Work
  | 0,i,v => (get o i).bind fun
    | .done => .done (.normal (some v))
    | _ => .blocked "expected array exhaustion"
  | n+1,i,v => (get o i).bind fun
    | .value item => (use item).bind fun exit =>
      fetch (TryLoop.carry v exit) fun next => drain o use n (i+1) next
    | _ => .blocked "expected an array value"

theorem drain_eq {use : Objects.Value → Work} {original : JumpGroup.Use}
    (ok : ∀ v, Implements (use v) (original v)) (lit : Literal xs o)
    (small : xs.length ≤ Objects.Arrays.maxLength) (bound : i+n = xs.length)
    (prior s) : effect (drain o use n i prior) s = JumpGroup.drain original xs n i prior s := by
  induction n generalizing i prior s with
  | zero =>
    have hit : Pull .direct o i (.done,realm o) :=
      .endOf (Objects.Arrays.literal_length lit).1 (Nat.le_of_eq bound.symm)
    rw [drain,sequence,get_eq hit];rfl
  | succ n ih =>
    have rest : i+1+n = xs.length := by rw [Nat.add_assoc,Nat.add_comm 1 n];exact bound
    have inside : i < xs.length := rest ▸ Nat.le_add_right (i+1) n
    have hit : Pull .direct o i (.value (elementAt xs i),realm o) :=
      (ForOf.Sparse.literal_step lit inside small .direct).1
    rw [drain,sequence,get_eq hit]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,ok,JumpGroup.drain]
    apply continue_eq
    rintro ⟨exit,t⟩
    apply lookup_eq
    intro next; exact ih rest next t

def valueLoop (target : String) (msg : Text) : Iteration := fun ls =>
  fetch (Objects.Arrays.literal (some 1) triple) fun obj =>
    drain obj (byValue target msg ls) 3 0 .undef

theorem values_eq (target msg ls) :
    Implements (valueLoop target msg ls) (JumpGroup.valueLoop target msg ls) := by
  intro s
  have small : triple.length ≤ Objects.Arrays.maxLength := by decide
  have lit := ForOf.Sparse.build small
  rw [valueLoop,Flow.Linear.lookup,show Objects.Arrays.literal (some 1) triple = _ from lit]
  exact drain_eq (byValue_eq target msg ls) lit small (n := 3) (i := 0) rfl .undef s

end JsProof.Test262.JumpGroupComposition
