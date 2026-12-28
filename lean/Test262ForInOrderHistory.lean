import Test262ForInOrderSetup

/-!
Each setup call is tied to ordinary object transitions.
Redefinition of an existing key preserves its position. A successful
delete followed by insertion places the name at the end of creation
order, before the independent array-index sort.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open GeneratorMeta (ascii key num flag str Store)
open JsProof.Values (Text)
open JsProof.Objects.Properties (Fields Applied)
open JsProof.Objects.ForIn (still run Walk budget)

theorem literal_unique (o : Objects.Object) (unique : o.Unique) (xs : Entries) :
    (literal o xs).Unique := by
  induction xs generalizing o with
  | nil => exact unique
  | cons entry tail ih => exact ih _ (unique.put _ _)

theorem redefine {o t : Objects.Object} {k : Objects.Key} {d : Fields} {old}
    (present : o.own k = some old) (validated : Applied o k d t) :
    t.creationOrder = o.creationOrder ∧ t.ownKeys = o.ownKeys := by
  have order := validated.ordered
  rw [present] at order
  have eq : t.creationOrder = o.creationOrder := order
  refine ⟨eq,?_⟩
  unfold Objects.Object.ownKeys
  rw [eq]

theorem reinsert (o : Objects.Object) (k : Objects.Key) (d : Objects.Descriptor) :
    ((o.erase k).put k d).creationOrder =
      o.creationOrder.filter (fun q => decide (q ≠ k)) ++ [k] := by
  rw [Objects.Object.creationOrder_put,Objects.Object.own_erase,
    Objects.Object.creationOrder_erase]
  rfl

inductive Prepared : Store → List Change → Store → Prop where
  | empty : Prepared h [] h
  | write : Objects.Set inert h 0 (.string k) v (.object 0) 3 (.normal true,u) →
      Prepared u tail t → Prepared h (.put k v :: tail) t
  | define : h.node 0 = some o → Applied o (.string k) fields new →
      Prepared (h.setNode 0 new) tail t → Prepared h (.define k fields :: tail) t
  | delete : Properties.delete h 0 (.string k) = some (.normal true,u) →
      Prepared u tail t → Prepared h (.remove k :: tail) t
  | attach : Objects.Prototypes.set h 0 (some 1) = some (.normal true,u) →
      Objects.Prototypes.Modified h 0 (some 1) (.normal true,u) →
      Prepared u tail t → Prepared h (.attach :: tail) t

theorem written {h t : Store} {k : Text} {v : Objects.Value} :
    write h k v = some t ↔
      Objects.Set inert h 0 (.string k) v (.object 0) 3 (.normal true,t) := by
  rw [Objects.set_iff]
  unfold write Objects.strictSet
  cases Objects.set inert h 0 (.string k) v (.object 0) 3 with
  | none => constructor <;> intro eq <;> cases eq
  | some out =>
    obtain ⟨completion,u⟩ := out
    cases completion with
    | normal ok =>
      cases ok
      · constructor <;> intro eq <;> cases eq
      · constructor <;> intro eq <;> cases eq <;> rfl
    | typeError | throwValue => constructor <;> intro eq <;> cases eq

variable {h t : Store} {ops : List Change}

theorem Prepared.computes (history : Prepared h ops t) : applyAll h ops = some t := by
  induction history with
  | empty => rfl
  | write put _ ih =>
    rw [applyAll,change,written.mpr put]
    exact ih
  | define node applied _ ih =>
    rw [applyAll,change,node]
    dsimp only [Bind.bind,Option.bind]
    rw [Objects.Properties.define_iff.mpr applied]
    exact ih
  | delete removed _ ih =>
    rw [applyAll,change,removed]
    exact ih
  | attach set _ _ ih =>
    rw [applyAll,change,set]
    exact ih

theorem prepared_iff : applyAll h ops = some t ↔ Prepared h ops t := by
  refine ⟨fun eq => ?_,Prepared.computes⟩
  induction ops generalizing h with
  | nil => cases eq; exact .empty
  | cons op ops ih =>
    rw [applyAll] at eq
    obtain ⟨u,changed,more⟩ := Objects.ForIn.unpack eq
    have tail := ih more
    cases op with
    | put => exact .write (written.mp changed) tail
    | define =>
      rw [change] at changed
      obtain ⟨_,node,changed⟩ := Objects.ForIn.unpack changed
      obtain ⟨_,defn,changed⟩ := Objects.ForIn.unpack changed
      cases changed
      exact .define node (Objects.Properties.define_iff.mp defn) tail
    | remove k =>
      rw [change] at changed
      obtain ⟨⟨comp,new⟩,delete,changed⟩ := Objects.ForIn.unpack changed
      cases comp with
      | normal b =>
        cases b
        · cases changed
        · cases changed; exact .delete delete tail
      | typeError | throwValue => cases changed
    | attach =>
      rw [change] at changed
      obtain ⟨⟨comp,new⟩,set,changed⟩ := Objects.ForIn.unpack changed
      cases comp with
      | normal b =>
        cases b
        · cases changed
        · cases changed; exact .attach set (Objects.Prototypes.set_sound set) tail
      | typeError | throwValue => cases changed

end JsProof.Test262.ForInOrder
