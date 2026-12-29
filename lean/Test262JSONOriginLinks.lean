import Test262JSONOriginRules

/-! Every parse-record edge resolves to the exact original slot.
Extending the table while reading later siblings preserves prior
indices, including distinct occurrences with equal primitive values. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONOrigin
open Objects JSONSlice
open Values (Text)
open GeneratorMeta (V Store)

def Extends (a b : Book) :=
  ∀ {i node}, lookup a i = some node → lookup b i = some node

def Resolves (o : Object) (book : Book) (refs : Edges) :=
  ∀ {k i}, refFor k refs = some i →
    ∃ row, lookup book i = some row ∧ o.own (.string k) = some (.fresh row.value)

def Linked (h : Store) (book : Book) (row : Node) : Prop :=
  match row.value with
  | .primitive _ => ∃ xs rest, Atom xs row rest
  | .object i => ∃ o, h.node i = some o ∧ Resolves o book row.children
  | .symbol _ => False

def Complete (h : Store) (book : Book) :=
  ∀ {i row}, lookup book i = some row → Linked h book row

variable {h : Store} {a b c : Book} {v : V} {xs : Text} {f : Fragment}
  {o : Object} {refs : Edges} {i : Nat} {row : Node}

theorem below (hit : lookup a i = some row) : i < a.length := by
  induction a with
  | nil => cases hit
  | cons next rest ih =>
    rw [lookup] at hit
    by_cases eq : i = rest.length
    · subst i; exact Nat.lt_succ_self _
    · rw [ite_eq_right eq] at hit
      exact Nat.lt_succ_of_lt (ih hit)

theorem older (row : Node) (book : Book) : Extends book (row::book) := by
  intro i _ found
  rw [lookup,ite_eq_right (Nat.ne_of_lt (below found))]
  exact found

theorem Extends.trans (x : Extends a b) (y : Extends b c) : Extends a c :=
  fun hit => y (x hit)

theorem Resolves.lift (known : Resolves o a refs) (later : Extends a b) :
    Resolves o b refs := by
  intro k i hit
  obtain ⟨node,prior,slot⟩ := known hit
  exact ⟨node,later prior,slot⟩

theorem Linked.lift (known : Linked h a row) (later : Extends a b) : Linked h b row := by
  unfold Linked at known ⊢
  cases heq : row.value <;> rw [heq] at known
  case object i =>
    obtain ⟨obj,found,links⟩ := known
    exact ⟨obj,found,links.lift later⟩
  all_goals exact known

theorem Complete.add (old : Complete h a) (new : Linked h a row) : Complete h (row::a) := by
  intro i r hit
  rw [lookup] at hit
  by_cases eq : i = a.length
  · rw [ite_eq_left eq] at hit
    cases hit
    exact new.lift (older _ _)
  · rw [ite_eq_right eq] at hit
    exact (old hit).lift (older _ _)

theorem Resolves.add {k} (seen : Resolves o a refs)
    (own : o.own (.string k) = some (.fresh row.value)) :
    Resolves o (row::a) ((k,a.length)::refs) := by
  intro name j hit
  rw [refFor] at hit
  by_cases eq : k = name
  · subst name
    rw [ite_eq_left rfl] at hit
    cases hit
    exact ⟨row,by rw [lookup,ite_eq_left rfl],own⟩
  · rw [ite_eq_right eq] at hit
    exact seen.lift (older _ _) hit

theorem linked (ok : Recorded h a v xs f) :
    Extends a f.rows ∧ (Complete h a → Complete h f.rows ∧ Linked h f.rows f.root) := by
  apply Recorded.rec
    (motive_1 := fun book _ _ part _ =>
      Extends book part.rows ∧ (Complete h book → Complete h part.rows ∧ Linked h part.rows part.root))
    (motive_2 := fun obj _ edges book _ members _ =>
      Extends book members.rows ∧ (Complete h book → Resolves obj book edges →
        Complete h members.rows ∧ Resolves obj members.rows members.refs)) _ _ _ _ ok
  · intro text row rest d book atom same
    refine ⟨fun p => p,fun prior => ⟨prior,?_⟩⟩
    change Linked h book row
    rw [Linked,same]
    exact ⟨text,rest,atom⟩
  · intro idx obj input array rest book members raw node _ _ _ children
    refine ⟨children.1,?_⟩
    intro prior
    have empty : Resolves obj book [] := by intro _ _ impossible; cases impossible
    obtain ⟨all,edges⟩ := children.2 prior empty
    exact ⟨all,obj,node,edges⟩
  · intro _ _ _ _ _ _ _
    exact ⟨fun p => p,fun memory links => ⟨memory,links⟩⟩
  · intro array edges input name body book value child obj members _ slot entry _ sub tail
    refine ⟨Extends.trans sub.1 (Extends.trans (older child.root child.rows) tail.1),?_⟩
    intro prior before
    obtain ⟨all,childOK⟩ := sub.2 prior
    apply tail.2 (all.add childOK)
    apply Resolves.add (before.lift sub.1)
    rw [entry.span.1]
    exact slot

theorem Captured.complete (ok : Captured h v xs f) : Complete h f.rows ∧ Linked h f.rows f.root :=
  (linked ok.1).2 (by intro _ _ impossible; cases impossible)

theorem primitive_origin {d} (ok : Complete h a) (found : lookup a i = some row)
    (atom : row.value = .primitive d) :
    ∃ text rest, Atom text row rest ∧
      (Reviver.Edition.es2026 (table a) (some row.record)).context (.primitive d) =
        some ⟨some row.source⟩ := by
  have checked := ok found
  rw [Linked,atom] at checked
  obtain ⟨text,rest,token⟩ := checked
  exact ⟨text,rest,token,Reviver.original_primitive _ _ _ atom⟩

theorem child_at {parent : Node} {k childId}
    (ok : Complete h a) (origin : Linked h a parent) (current : parent.value = .object i)
    (ref : refFor k parent.children = some childId) :
    ∃ o child, h.node i = some o ∧ o.own (.string k) = some (.fresh child.value) ∧
      Linked h a child ∧
      (Reviver.Edition.es2026 (table a) (some parent.record)).descend (.object i) k =
        .es2026 (table a) (some child.record) := by
  rw [Linked,current] at origin
  obtain ⟨o,here,links⟩ := origin
  obtain ⟨child,found,slot⟩ := links ref
  refine ⟨o,child,here,slot,ok found,?_⟩
  rw [Reviver.unchanged_child _ _ _ _ current]
  change Reviver.Edition.es2026 (table a) ((refFor k parent.children).bind (table a)) = _
  rw [ref]
  change Reviver.Edition.es2026 (table a) ((lookup a childId).map Node.record) = _
  rw [found]
  rfl

end JsProof.Test262.JSONOrigin
