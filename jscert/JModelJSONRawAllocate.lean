import JModelJSONEffect
import FlowClassIntegrityRun
import ObjectJSONRaw

/-!
Allocate the marked object in its initial writable shape, run SetIntegrityLevel,
then test the result through TestIntegrityLevel. The execution is equal
to fresh allocation of the final frozen representation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRawAllocate
open Objects
open Objects.JSONRaw (Registry create mark frozen)
open Values (Text)
open AsyncMachine (Ends)
open Flow.Linear (Code)

def allocate (xs : Text) : Code Objects.JSONRaw.State ObjectId :=
  .action (fun s => some ((mark s).allocate (Objects.JSONRaw.initial xs))) "raw allocation"

def integrity (i : ObjectId) (task : Integrity.Task) : JSONEffect.Op Registry Bool :=
  Flow.Integrity.run (Flow.Integrity.methods Integrity.ordinary) i task

theorem runs {s i task t} :
    Ends (integrity i task) s (.normal true) t ↔
      Integrity.Runs Integrity.ordinary s i task (.normal true,t) := by
  rw [AsyncMachine.relation]
  exact (Flow.Integrity.run_iff (Flow.Integrity.models _ _) i task).trans Integrity.run_iff

def Built (s : Objects.JSONRaw.State) (xs : Text) (i : ObjectId) (t : Objects.JSONRaw.State) :=
  ∃ u, Ends (allocate xs) s i u ∧
    Ends (integrity i (.set .frozen)) u (.normal true) t ∧
    Ends (integrity i (.check .frozen)) t (.normal true) t

theorem concrete (s : Objects.JSONRaw.State) (xs : Text) :
    Built s xs (create s xs).1 (create s xs).2 := by
  have effects := Objects.JSONRaw.constructed s xs
  dsimp only at effects
  exact ⟨_,ImmutableMachine.action.mpr rfl,runs.mpr effects.2.1,runs.mpr effects.2.2⟩

theorem unique {s xs i j t u} (a : Built s xs i t) (b : Built s xs j u) :
    i = j ∧ t = u := by
  obtain ⟨_,first,freeze,_⟩ := a
  obtain ⟨_,other,apply,_⟩ := b
  obtain ⟨rfl,rfl⟩ := AsyncMachine.unique first other
  exact ⟨rfl,(AsyncMachine.unique freeze apply).2⟩

theorem built {s xs i t} : Built s xs i t ↔ create s xs = (i,t) := by
  constructor
  · intro h
    obtain ⟨name,heap⟩ := unique (concrete s xs) h
    exact Prod.ext name heap
  · intro eq
    have canonical := concrete s xs
    rw [eq] at canonical
    exact canonical

theorem fresh {s xs i t} (h : Built s xs i t) :
    s.node i = none ∧ t.node i = some (frozen xs) ∧ t.extra = i :: s.extra ∧
    ∀ j old, s.node j = some old → t.node j = some old := by
  have p := Objects.JSONRaw.created s xs
  rw [built.mp h] at p
  exact p

end JsProof.JSCert.Registered.JSONRawAllocate
