import Test262ArgumentsState

/-! Properties of the live parameter map. Writing a formal retains
all flags of the indexed descriptor. The synchronization judgment
can discard links, preserves every heap node and never adds aliases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

variable {i : ObjectId} {h t : Store} {l : Link} {ls rest : List Link} {o : Object}

theorem strict_unmapped (p : Program) (vs : List V) (h : Store) (i : ObjectId) :
    (setup true p vs h i).links = [] := rfl

theorem no_formals (i : Nat) (vs : List V) : aliases i [] vs = [] := by
  cases vs <;> rfl

theorem no_actuals (i : Nat) (names : List String) : aliases i names [] = [] := by
  cases names <;> rfl

theorem alias_length (i : Nat) (names : List String) (vs : List V) :
    (aliases i names vs).length = min names.length vs.length := by
  induction names generalizing vs i with
  | nil => rw [no_formals,List.length_nil,List.length_nil,Nat.zero_min]
  | cons n ns ih =>
    cases vs with
    | nil => rw [no_actuals,List.length_nil,List.length_nil,Nat.min_zero]
    | cons x xs =>
      rw [aliases,List.length_cons,ih,List.length_cons,List.length_cons,Nat.succ_min_succ]

def Written (i : ObjectId) (h : Store) (l : Link) (t : Store) : Prop :=
  ∃ v o old e c, DescriptorScripts.lookup h l.name = some v ∧ h.node i = some o ∧
    o.own l.key = some (.data old true e c) ∧
    t = h.setNode i (o.put l.key (.data v true e c))

theorem writeThrough_iff : writeThrough i h l = some t ↔ Written i h l t := by
  unfold writeThrough Written
  constructor
  · intro ok
    obtain ⟨v,read,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨obj,get,more⟩ := Assign.bind_some_iff.mp next
    obtain ⟨entry,own,done⟩ := Assign.bind_some_iff.mp more
    cases entry with
    | accessor => cases done
    | data old w e c =>
      cases w
      · cases done
      · cases done
        exact ⟨v,obj,old,e,c,read,get,own,rfl⟩
  · rintro ⟨v,obj,old,e,c,read,get,own,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨v,read,Assign.bind_some_iff.mpr ⟨obj,get,
      Assign.bind_some_iff.mpr ⟨_,own,rfl⟩⟩⟩

theorem Written.index (ok : Written i h l t) :
    ∃ v updated e c, DescriptorScripts.lookup h l.name = some v ∧
      t.node i = some updated ∧ updated.own l.key = some (.data v true e c) := by
  obtain ⟨v,obj,old,e,c,read,get,_,rfl⟩ := ok
  exact ⟨v,_,e,c,read,Heap.node_setNode get _,obj.own_put _ _⟩

theorem Written.frame (ok : Written i h l t) :
    ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact fun _ other => h.node_setNode_other other _

def updatedBinding (o : Object) (l : Link) (v : V) :=
  (Arguments.Binding.mk v true).sync (o.own l.key)

def retain (o : Object) (l : Link) (v : V) (rest : List Link) :=
  if (updatedBinding o l v).linked then l::rest else rest

inductive Refreshed (o : Object) : Store → List Link → Store → List Link → Prop where
  | done (h : Store) : Refreshed o h [] h []
  | next {h t : Store} {l : Link} {ls rest : List Link} {v : V} :
    DescriptorScripts.lookup h l.name = some v →
    Refreshed o (bindName h l.name (updatedBinding o l v).value) ls t rest →
    Refreshed o h (l::ls) t (retain o l v rest)

theorem sync_iff : sync o h ls = some (t,rest) ↔ Refreshed o h ls t rest := by
  constructor
  · induction ls generalizing h t rest with
    | nil =>
      intro ok
      cases ok
      exact .done _
    | cons a more ih =>
      intro ok
      rw [sync] at ok
      obtain ⟨v,read,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨u,next⟩,go,finish⟩ := Assign.bind_some_iff.mp tail
      cases finish
      exact .next read (ih go)
  · intro steps
    induction steps with
    | done => rfl
    | @next h t l ls rest v read _ ih =>
      rw [sync]
      exact Assign.bind_some_iff.mpr ⟨v,read,Assign.bind_some_iff.mpr ⟨(t,rest),ih,rfl⟩⟩

theorem Refreshed.nodes (steps : Refreshed o h ls t rest) : t.nodes = h.nodes := by
  induction steps with
  | done => rfl
  | next _ _ ih => exact ih

theorem Refreshed.no_new_links (steps : Refreshed o h ls t rest) (mem : l ∈ rest) : l ∈ ls := by
  induction steps with
  | done => exact mem
  | @next h t a ls rest v _ _ ih =>
    unfold retain at mem
    split at mem
    · cases mem with
      | head => exact .head _
      | tail _ old => exact .tail _ (ih old)
    · exact .tail _ (ih mem)

end JsProof.Test262.ArgumentScripts
