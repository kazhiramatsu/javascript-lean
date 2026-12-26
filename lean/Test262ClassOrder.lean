import Test262ClassInit

/- Consequences for arbitrary layers, receiver identities and stores.
   Installation is simultaneous from the viewpoint of field initializers.
   Failed base initialization cannot install later derived layers. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

theorem addMethods_preserves (receiver owner : ObjectId) (a : Address) (s : Slot)
    {h next : Store} {methods : List (String × Slot)}
    (present : findSlot h a = some s)
    (added : addMethods receiver owner h methods = (.normal (),next)) :
    findSlot next a = some s := by
  induction methods generalizing h with
  | nil =>
    cases added
    exact present
  | cons entry rest ih =>
    obtain ⟨name,slot⟩ := entry
    cases fresh : findSlot h ⟨receiver,owner,name⟩ with
    | some old =>
      simp only [addMethods,install,fresh] at added
      cases added
    | none =>
      simp only [addMethods,install,fresh] at added
      have ne : a ≠ ⟨receiver,owner,name⟩ := by
        intro eq
        rw [eq,fresh] at present
        cases present
      exact ih ((find_other h ne slot).trans present) added

theorem addMethods_contains (receiver owner : ObjectId) (label : String) (s : Slot)
    {h next : Store} {methods : List (String × Slot)}
    (member : (label,s) ∈ methods)
    (added : addMethods receiver owner h methods = (.normal (),next)) :
    findSlot next ⟨receiver,owner,label⟩ = some s := by
  induction methods generalizing h with
  | nil => cases member
  | cons entry rest ih =>
    obtain ⟨name,slot⟩ := entry
    cases fresh : findSlot h ⟨receiver,owner,name⟩ with
    | some old =>
      simp only [addMethods,install,fresh] at added
      cases added
    | none =>
      simp only [addMethods,install,fresh] at added
      cases List.mem_cons.mp member with
      | inl eq =>
        cases eq
        exact addMethods_preserves receiver owner _ _ (find_put _ _ _) added
      | inr later => exact ih later added

theorem methods_ready_before_first_field (f : Apply) (receiver : ObjectId)
    (h next : Store) (layer : Layer)
    (added : addMethods receiver layer.owner h layer.methods = (.normal (),next)) :
    (∀ label slot, (label,slot) ∈ layer.methods →
      findSlot next ⟨receiver,layer.owner,label⟩ = some slot) ∧
    initLayer f receiver h layer = initFields f receiver layer.owner next layer.fields :=
  ⟨fun label slot member => addMethods_contains _ _ label slot member added,
    methods_first f receiver h next layer added⟩

theorem initialized_append (f : Apply) (o : ObjectId) (h next : Store)
    (bases derived : List Layer)
    (done : initializeAll f o h bases = some (.normal (),next)) :
    initializeAll f o h (bases ++ derived) = initializeAll f o next derived := by
  induction bases generalizing h with
  | nil =>
    cases Option.some.inj done
    rfl
  | cons base bases ih =>
    cases init : initLayer f o h base with
    | none => simp only [initializeAll,init] at done; cases done
    | some pair =>
      obtain ⟨c,h'⟩ := pair
      cases c with
      | normal u =>
        cases u
        rw [List.cons_append,base_success f o h h' base _ init]
        rw [base_success f o h h' base _ init] at done
        exact ih h' done
      | typeError => rw [base_exception f o h h' base _ init] at done; cases done
      | throwValue => simp only [initializeAll,init] at done; cases done

theorem failed_append (f : Apply) (o : ObjectId) (h next : Store)
    (bases derived : List Layer)
    (failed : initializeAll f o h bases = some (.typeError,next)) :
    initializeAll f o h (bases ++ derived) = some (.typeError,next) := by
  induction bases generalizing h with
  | nil => cases failed
  | cons base bases ih =>
    cases init : initLayer f o h base with
    | none => simp only [initializeAll,init] at failed; cases failed
    | some pair =>
      obtain ⟨c,h'⟩ := pair
      cases c with
      | normal u =>
        cases u
        rw [List.cons_append,base_success f o h h' base _ init]
        rw [base_success f o h h' base _ init] at failed
        exact ih h' failed
      | typeError =>
        rw [base_exception f o h h' base _ init] at failed
        rw [List.cons_append,base_exception f o h h' base _ init]
        exact failed
      | throwValue => simp only [initializeAll,init] at failed; cases failed

def fieldLayer (owner : ObjectId) (label : String) (v : Datum) : Layer :=
  {owner,fields := [⟨label,true,.value (.literal v)⟩]}

theorem one_field (f : Apply) (o c : ObjectId) (h : Store) (label : String) (v : Datum)
    (missing : findSlot h ⟨o,c,label⟩ = none) :
    initLayer f o h (fieldLayer c label v) =
      some (.normal (),putSlot h ⟨o,c,label⟩ (.field v)) := by
  have write : install h ⟨o,c,label⟩ (.field v) =
      (.normal (),putSlot h ⟨o,c,label⟩ (.field v)) := by
    rw [install,missing]
  change (install h ⟨o,c,label⟩ (.field v)).bind
    (fun _ next => some (.normal (),next)) = _
  rw [write]
  rfl

-- A derived object can carry two slots with the same spelling. Each
-- inherited closure still observes its own lexical field.
theorem inherited_pair (f : Apply) (o base derived : ObjectId) (h : Store)
    (label : String) (x y : Datum) (distinct : base ≠ derived)
    (first : findSlot h ⟨o,base,label⟩ = none)
    (second : findSlot h ⟨o,derived,label⟩ = none) :
    ∃ next, initializeAll f o h [fieldLayer base label x,fieldLayer derived label y] =
        some (.normal (),next) ∧
      privateRead f next ⟨o,base,label⟩ = some (.normal x,next) ∧
      privateRead f next ⟨o,derived,label⟩ = some (.normal y,next) := by
  let middle := putSlot h ⟨o,base,label⟩ (.field x)
  let final := putSlot middle ⟨o,derived,label⟩ (.field y)
  have fresh : findSlot middle ⟨o,derived,label⟩ = none :=
    (different_class h _ _ _ _ (Ne.symm distinct) _).trans second
  refine ⟨final,?_,?_,?_⟩
  · rw [base_success f o h middle _ _ (one_field f o _ h _ x first),
        base_success f o middle final _ _ (one_field f o _ middle _ y fresh)]
    rfl
  · have slot : findSlot final ⟨o,base,label⟩ = some (.field x) :=
      (different_class middle _ _ _ _ distinct _).trans (find_put _ _ _)
    rw [privateRead,slot]
  · have slot : findSlot final ⟨o,derived,label⟩ = some (.field y) := find_put _ _ _
    rw [privateRead,slot]

-- During a base field initializer 'this.g()' already dispatches to the
-- derived prototype. If g immediately calls a missing private method,
-- dispatch fails before any later layer can install that method.
theorem before_super_return (n : Nat) (h : Store) (o base derived id : ObjectId)
    (field method label : String) (result : Action) (later : List Layer)
    (dispatch : publicMethod h o method = some id)
    (closure : lookup id h.extra.functions =
       some ⟨derived,⟨some (.call .self label (.literal .undef)),result⟩⟩)
    (missing : findSlot h ⟨o,derived,label⟩ = none) :
    initializeAll (applyCode (n+1)) o h
      ({owner := base,fields := [⟨field,false,.publicCall method⟩]} :: later) =
      some (.typeError,h) := by
  have abrupt : perform (applyCode n) h ⟨derived,o,.undef⟩
      (.call .self label (.literal .undef)) = some (.typeError,h) :=
    (wrong_brand (applyCode n) h _ .undef missing).2.2
  have called : applyCode (n+1) id o .undef h = some (.typeError,h) := by
    rw [lexical_receiver n h id o .undef _ closure]
    exact abrupt_effect (applyCode n) h h _ _ result abrupt
  have failed : perform (applyCode (n+1)) h ⟨base,o,.undef⟩ (.publicCall method) =
      some (.typeError,h) := by
    simp only [perform,dispatch]
    exact called
  apply base_exception
  exact field_exception (applyCode (n+1)) o base h h ⟨field,false,.publicCall method⟩ [] failed

end JsProof.Test262.Classes
