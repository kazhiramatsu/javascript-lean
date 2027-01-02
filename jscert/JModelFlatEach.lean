import JModelArraySource
import Test262ArrayFlatLike

/-!
A relation for a list of commands, a reader for an arbitrary returned
object, and their executable counterparts. Sparse array-like and typed
array receivers differ in how they implement an invocation. Both pass
the returned identity and heap to the same subsequent checks.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatEach
open Test262 ArraySegment
open ArrayFlatLike
open IteratorCells (Memory)
variable {h t z : Memory} {A : Type} {op : A → Part Memory}
  {check : Memory → A → Memory → Prop} {step : Memory → A → Option Memory}

theorem relation {xs : List A}
    (eq : ∀ {a h t}, (op a).seen h t ↔ check h a t) :
    (series op xs).seen h z ↔ Each check h xs z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    constructor
    · rintro ⟨u,head,tail⟩; exact .cons (eq.mp head) (ih.mp tail)
    · intro ok; cases ok with | cons a b => exact ⟨_,eq.mpr a,ih.mpr b⟩

theorem runner {xs : List A} (eq : ∀ {a h}, (op a).run h = step h a) :
    (series op xs).run h = runEach step h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change ((op x).run h >>= (series op xs).run) = _
    rw [eq,runEach]
    cases step h x with
    | none => rfl
    | some _ => exact ih

theorem split_at {x : A} {xs ys : List A}
    (eq : ∀ {a h t}, (op a).seen h t ↔ check h a t)
    (ok : Trace (series op (xs ++ x :: ys)) h z) :
    ∃ t u, Trace (series op xs) h t ∧ check t x u ∧ Trace (series op ys) u z := by
  obtain ⟨t,left,right⟩ := trace_split.mp ok
  obtain ⟨u,head,tail⟩ := continue_iff.mp right
  exact ⟨t,u,left,eq.mp head.retains,tail⟩

def entry : Part Memory := update ArrayFlatLike.enter Entered (fun ok => entered ok)

def inspectArray (j : Nat) (want : ArrayFlat.Term) : Part Memory :=
  update (fun h => observe h j want) (fun h => Observed h j want) (fun ok => observed ok)

def returned (f : Memory → Option ArrayFlat.Reply) (r : Memory → ArrayFlat.Reply → Prop)
    (ok : ∀ {h out}, f h = some out → r h out) (k : Nat → Part Memory) : Part Memory :=
  deliver f (fun h v t => r h (v,t)) (fun seen => ok seen) fun
    | .normal (.object j) =>
      gate (fun t => decide (t.extra.bad = false)) (fun t => t.extra.bad = false)
        (fun good => of_decide_eq_true good) (k j)
    | _ => update (fun _ => none) (fun _ _ => False) (fun h => nomatch h)

theorem returned_iff {f r ok k} :
    (returned f r ok k).seen h z ↔
      ∃ j t, r h (.normal (.object j),t) ∧ t.extra.bad = false ∧ (k j).seen t z := by
  constructor
  · rintro ⟨c,t,run,tail⟩
    cases c with
    | normal v =>
      cases v with
      | object j => exact ⟨j,t,run,tail⟩
      | _ => exact False.elim tail
    | _ => exact False.elim tail
  · rintro ⟨j,t,run,tail⟩; exact ⟨.normal (.object j),t,run,tail⟩

theorem returned_run {f r ok k} :
    (returned f r ok k).run h =
      (do let (.normal (.object j),t) ← f h | none
          guard (decide (t.extra.bad = false))
          (k j).run t) := by
  change ((f h).bind _) = _
  cases f h with
  | none => rfl
  | some out =>
    obtain ⟨c,t⟩ := out
    cases c with
    | normal v => cases v <;> rfl
    | _ => rfl

end JsProof.JSCert.Registered.FlatEach
