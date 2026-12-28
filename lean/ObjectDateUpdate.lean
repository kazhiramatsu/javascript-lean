import ObjectDateConvert

/-!
The receiver slot is read once. Run conversion against the current store
and compute the edit from the old time, even if the conversion has written
a new one. The final slot write preserves all other conversion effects.
These laws quantify over the user-supplied, stateful coercion operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

variable {S : Type} {w t u : World S} {f : Coerce S} {args : List Value}
  {i : ObjectId} {e : Epoch} {m : Method} {ns : List Epoch} {a : Edit}

theorem invoke (present : w.internal i = some e) (callable : m.arity ≠ 0)
    (args : List Value) (f : Coerce S) :
    enter w (.object i) args (setter m f) = finish m i e (convert f (supplied m args) w) := by
  rw [accepted present,setter,ite_eq_right callable]

theorem commit (present : w.internal i = some e) (callable : m.arity ≠ 0)
    (calls : convert f (supplied m args) w = some (.normal ns,t))
    (change : edit m e ns = some a) :
    enter w (.object i) args (setter m f) = some (.normal a.result,a.after t i) := by
  rw [invoke present callable, calls,finish,change]
  rfl

theorem abrupt (present : w.internal i = some e) (callable : m.arity ≠ 0) {v}
    (calls : convert f (supplied m args) w = some (.throwValue v,t)) :
    enter w (.object i) args (setter m f) = some (.throwValue v,t) := by
  rw [invoke present callable,calls]; rfl

theorem typeError (present : w.internal i = some e) (callable : m.arity ≠ 0)
    (calls : convert f (supplied m args) w = some (.typeError,t)) :
    enter w (.object i) args (setter m f) = some (.typeError,t) := by
  rw [invoke present callable,calls]; rfl

theorem leaves_inner_update (present : w.internal i = some e) (callable : m.arity ≠ 0)
    (calls : convert f (supplied m args) w = some (.normal ns,t))
    (invalid : edit m e ns = some .leave) :
    enter w (.object i) args (setter m f) = some (.normal .invalid,t) :=
  commit present callable calls invalid

theorem overwrites_inner_update {v} (present : w.internal i = some e) (callable : m.arity ≠ 0)
    (calls : convert f (supplied m args) w = some (.normal ns,t))
    (assign : edit m e ns = some (.store v)) :
    enter w (.object i) args (setter m f) = some (.normal v,t.put i v) ∧
    (t.put i v).internal i = some v ∧ (t.put i v).heap = t.heap ∧
    ∀ j, j ≠ i → (t.put i v).internal j = t.internal j :=
  ⟨commit present callable calls assign,t.put_here _ _,rfl,fun _ ne => t.put_other ne _⟩

inductive Update (m : Method) (f : Coerce S) (w : World S) (i : ObjectId) (args : List Value) :
    Completion Epoch → World S → Prop where
  | normal {e : Epoch} {ns : List Epoch} {a : Edit} {t : World S} : w.internal i = some e → m.arity ≠ 0 →
      Converts f (supplied m args) w (.normal ns) t → edit m e ns = some a →
      Update m f w i args (.normal a.result) (a.after t i)
  | abrupt {e : Epoch} {t : World S} : w.internal i = some e → m.arity ≠ 0 →
      Converts f (supplied m args) w (.throwValue v) t → Update m f w i args (.throwValue v) t
  | error {e : Epoch} {t : World S} : w.internal i = some e → m.arity ≠ 0 →
      Converts f (supplied m args) w .typeError t → Update m f w i args .typeError t

theorem Update.run {c} (h : Update m f w i args c t) :
    enter w (.object i) args (setter m f) = some (c,t) := by
  cases h with
  | normal p allowed calls op => exact commit p allowed calls.eval op
  | abrupt p allowed calls => exact Dates.abrupt p allowed calls.eval
  | error p allowed calls => exact typeError p allowed calls.eval

theorem Update.unique {c c'} (x : Update m f w i args c t) (y : Update m f w i args c' u) :
    c = c' ∧ t = u :=
  Prod.mk.inj (Option.some.inj (x.run.symm.trans y.run))

theorem single {f : Coerce S} {v n} (one : m.arity ≠ 0) (call : f v w = some (.normal n,t)) :
    Converts f (supplied m [v]) w (.normal [n]) t := by
  have eq : supplied m [v] = [v] := by
    unfold supplied
    cases h : m.arity with
    | zero => exact False.elim (one h)
    | succ k => cases k <;> rfl
  rw [eq]
  exact .more call .done

end JsProof.Objects.Dates
