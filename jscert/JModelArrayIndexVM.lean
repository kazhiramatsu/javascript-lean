import JModelArrayLengthRestore
import ObjectArrayIndexEntry
import FlowClassOrdinarySet

/-!
For an own indexed definition the descriptor object or singleton bag is
read first. Validation, index growth and installation then use that live
heap. Reads and setter dispatch may name a different receiver from the
starting object. Deletion consults attributes without calling a getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIndexVM
open Objects Objects.Arrays
open Properties (Fields Hooks)
open ArrayLengthVM
open Flow.Linear (Code fetch effect)
variable {S : Type} {h t z : Heap S} {id fuel : Nat} {k : Key} {d : Fields}
  {hooks : Hooks S} {via : IndexEntry.Via} {call : Calls S} {v receiver : Objects.Value}

def Source (hooks : Hooks S) (fuel : Nat) (h : Heap S) (k : Key) (d : Fields) (t : Heap S) :
    IndexEntry.Via → Prop
  | .descriptor i =>
    Run (Flow.DescriptorEffect.descriptor hooks (fire hooks.call) fuel (.object i)) h (.normal d,t)
  | .bag i => ∃ o, h.node i = some o ∧
      Gather hooks fuel i h o.ownKeys (.normal [(k,d)],t)

theorem source_iff : Source hooks fuel h k d t via ↔ IndexEntry.Read hooks fuel h k d t via := by
  cases via with
  | descriptor i =>
    rw [Source,run_iff,Flow.Linear.effect_of_implements
      (Flow.DescriptorEffect.descriptor_iff (dispatched hooks.call) _ _)]
    exact Properties.convert_iff
  | bag i => exact exists_congr fun _ => and_congr_right fun _ => gather_iff

def Installed (hooks : Hooks S) (fuel : Nat) (h : Heap S) (id : ObjectId) (k : Key)
    (via : IndexEntry.Via) (z : Heap S) :=
  ∃ i d t o n w next, k.arrayIndex = some i ∧ Source hooks fuel h k d t via ∧
    t.node id = some o ∧ lengthOf o = some (n,w) ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (LengthRestore.chooseField n w k d) o)
      (Flow.VM.start (.done ()) next) ∧ z = t.setNode id next

theorem installed_iff :
    Installed hooks fuel h id k via z ↔ IndexEntry.Applied hooks fuel h id k via z := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr source_iff (and_congr_right fun _ =>
        and_congr_right fun _ => and_congr LengthRestore.choose_iff Iff.rfl)

theorem final (ok : Installed hooks fuel h id k via z) :
    ∃ i d t o n w next actual, k.arrayIndex = some i ∧ Source hooks fuel h k d t via ∧
      t.node id = some o ∧ lengthOf o = some (n,w) ∧
      Properties.Allowed o.extensible (o.own k) d actual ∧ z.node id = some next ∧
      next.own k = some actual ∧ lengthOf next = some (max n (i+1),w) ∧
      (∀ q, q ≠ k → q ≠ Assign.lengthKey → next.own q = o.own q) ∧ z = t.setNode id next := by
  obtain ⟨i,d,t,o,n,w,next,actual,idx,read,rest⟩ := (installed_iff.mp ok).result
  exact ⟨i,d,t,o,n,w,next,actual,idx,source_iff.mpr read,rest⟩

theorem unique (left : Installed hooks fuel h id k via t)
    (right : Installed hooks fuel h id k via z) : t = z :=
  Option.some.inj ((IndexEntry.apply_iff.mpr (installed_iff.mp left)).symm.trans
    (IndexEntry.apply_iff.mpr (installed_iff.mp right)))

def Write (call : Calls S) (h : Heap S) (id : ObjectId) (k : Key)
    (v receiver : Objects.Value) (fuel : Nat) (out : Outcome S Bool) :=
  Run (Flow.OrdinaryAccess.set (fire call) id k v receiver fuel) h out

theorem write_iff {out : Outcome S Bool} :
    Write call h id k v receiver fuel out ↔ Set call h id k v receiver fuel out := by
  rw [Write,run_iff,Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.set_iff (dispatched call) _ _ _ _ _)]
  exact Objects.set_iff.symm

def erase (id : ObjectId) (k : Key) : Code (Heap S) (Objects.Completion Bool) :=
  .read fun h => fetch (h.node id) fun o =>
    match o.own k with
    | none => .done (.normal true)
    | some a =>
      if a.configurable then .write (h.setNode id (o.erase k)) (.done (.normal true))
      else .done (.normal false)

theorem erase_effect (h : Heap S) (id : ObjectId) (k : Key) :
    effect (erase id k) h = Deletion.remove h id k := by
  rw [erase,effect,Deletion.remove]
  apply Flow.Linear.lookup_eq
  intro o
  cases o.own k with
  | none => rfl
  | some a => dsimp only; cases a.configurable <;> rfl

theorem erase_iff {out : Outcome S Bool} : Run (erase id k) h out ↔ Deletion.Removed h id k out := by
  rw [run_iff,erase_effect,Deletion.remove_iff]

end JsProof.JSCert.Registered.ArrayIndexVM
