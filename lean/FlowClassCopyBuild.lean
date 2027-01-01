import FlowClassCopyEntry
import FlowClassOrdinaryBuild
import FlowSeries

/-! Sequence entries on the new target while preserving the original
    caller's heap, symbol table and any callback writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

theorem series {X : Type} {step : X → Command Unit} {run : Realm → X → Option Realm}
    {walk : Realm → List X → Option Realm}
    (one : ∀ x s, effect (step x) s = (run s x).map unitAt)
    (nil : ∀ s, walk s [] = some s)
    (cons : ∀ s x xs, walk s (x::xs) = (run s x >>= fun u => walk u xs))
    (s : Realm) (items : List X) :
    effect (Flow.Series.compile step items) s = (walk s items).map unitAt := by
  induction items generalizing s with
  | nil => rw [nil]; rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,sequence,one,cons]
    cases run s x with
    | none => rfl
    | some u => exact ih u

def entries (i : ObjectId) := Flow.Series.compile (entry i)

theorem entries_effect (i s items) :
    effect (entries i items) s = (populate i s items).map unitAt :=
  series (run := fun h e => Entry.eval i h e) (entry_effect i)
    (fun _ => rfl) (fun _ _ _ => rfl) s items

theorem entries_iff {items} : Runs machine (entries i items) h () t ↔ Populates i h items t :=
  (after_iff (entries_effect ..)).trans (populate_iff ..)

def literal (items : List Entry) : Command ObjectId :=
  (Flow.OrdinaryAccess.fresh {}).bind fun id =>
    (entries id items).bind fun _ => .done id

theorem literal_effect (s items) :
    effect (literal items) s = CopyScripts.literal s items := by
  rw [literal,sequence,Flow.OrdinaryAccess.fresh,effect,effect,effect]
  change effect ((entries (s.allocate {}).1 items).bind fun _ =>
      .done (s.allocate {}).1) (s.allocate {}).2 = _
  rw [sequence,entries_effect]
  unfold CopyScripts.literal
  dsimp only
  cases populate (s.allocate {}).1 (s.allocate {}).2 items <;> rfl

theorem builds {items} : Runs machine (literal items) h i t ↔ Builds h items i t := by
  rw [runs_iff,literal_effect,literal_iff]

theorem entries_append {xs ys} :
    Runs machine (entries i (xs ++ ys)) h () t ↔
      ∃ u, Runs machine (entries i xs) h () u ∧ Runs machine (entries i ys) u () t :=
  Flow.Series.append

end JsProof.Test262.CopyScripts.CopyFlow
