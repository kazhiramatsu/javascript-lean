import Test262ModuleAncestors

/-!
A successful gather can neither awaken a parent with work outstanding
nor lose a parent whose last prerequisite finished. Selection by the
original order implements sorting without inventing any new ranks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleAncestors

variable {g : Graph} {s t u : State} {x : String} {todo tail rest : Names}

theorem Notifies.decreases (h : Notifies g s x tail t rest) (y : String) :
    t.pending y ≤ s.pending y := by
  cases h with
  | ignore _ => exact Nat.le_refl _
  | wait _ _ count =>
    by_cases eq : y = x
    · rw [eq,State.set]
      simp only [ite_true,count]
      exact Nat.le_succ _
    · simp only [State.set,eq,ite_false,Nat.le_refl]
  | last _ _ _ =>
    by_cases eq : y = x
    · simp only [State.enable,State.set,eq,ite_true,Nat.zero_le]
    · simp only [State.enable,State.set,eq,ite_false,Nat.le_refl]

theorem Gathers.decreases (h : Gathers g s todo t) (y : String) :
    t.pending y ≤ s.pending y := by
  induction h with
  | done => exact Nat.le_refl _
  | next first _ ih => exact Nat.le_trans ih (first.decreases y)

theorem Notifies.ready (h : Notifies g s x tail t rest) (y : String) :
    y ∈ t.ready ↔ y ∈ s.ready ∨ (s.pending y ≠ 0 ∧ t.pending y = 0) := by
  cases h with
  | ignore _ => simp only [not_and_self,or_false]
  | wait _ _ count =>
    by_cases eq : y = x
    · simp only [State.set,eq,ite_true,Nat.succ_ne_zero,and_false,or_false]
    · simp only [State.set,eq,ite_false,not_and_self,or_false]
  | last _ _ count =>
    by_cases eq : y = x
    · simp only [State.enable,State.set,List.mem_append,List.mem_singleton,eq,count,
        ite_true,or_true]
      exact ⟨fun _ => .inr ⟨Nat.one_ne_zero,trivial⟩,fun _ => trivial⟩
    · simp only [State.enable,State.set,List.mem_append,List.mem_singleton,eq,ite_false,
        not_and_self,or_false]

theorem Gathers.ready (h : Gathers g s todo t) (y : String) :
    y ∈ t.ready ↔ y ∈ s.ready ∨ (s.pending y ≠ 0 ∧ t.pending y = 0) := by
  induction h with
  | done => simp only [not_and_self,or_false]
  | @next s mid last x tail rest first more ih =>
    rw [ih,first.ready]
    constructor
    · rintro ((old|start)|later)
      · exact .inl old
      · exact .inr ⟨start.1,Nat.eq_zero_of_le_zero (start.2 ▸ more.decreases y)⟩
      · exact .inr ⟨fun z => later.1 (Nat.eq_zero_of_le_zero (z ▸ first.decreases y)),later.2⟩
    · rintro (old|⟨before,after⟩)
      · exact .inl (.inl old)
      · by_cases stop : mid.pending y = 0
        · exact .inl (.inr ⟨before,stop⟩)
        · exact .inr ⟨stop,after⟩

def member (x : String) : Names → Bool
  | [] => false
  | a :: xs => if x = a then true else member x xs

theorem member_iff {name xs} : member name xs = true ↔ name ∈ xs := by
  induction xs with
  | nil => simp only [member,Bool.false_eq_true,List.not_mem_nil]
  | cons x xs ih =>
    by_cases eq : name = x
    · rw [member,ite_eq_left eq,List.mem_cons]
      exact ⟨fun _ => .inl eq,fun _ => rfl⟩
    · rw [member,ite_eq_right eq,ih,List.mem_cons]
      exact ⟨.inr,fun h => h.resolve_left eq⟩

def sequence (g : Graph) (s : State) := g.order.filter (fun k => member k s.ready)

theorem listed (g : Graph) (t : State) : (sequence g t).Sublist g.order :=
  List.filter_sublist

theorem once (t : State) (consistent : g.order.Nodup) : (sequence g t).Nodup :=
  consistent.sublist (listed g t)

theorem Gathers.selected (h : Gathers g s todo t) (fresh : s.ready = []) (y : String) :
    y ∈ sequence g t ↔ y ∈ g.order ∧ s.pending y ≠ 0 ∧ t.pending y = 0 := by
  constructor
  · intro yes
    obtain ⟨mem,inList⟩ := List.mem_filter.mp yes
    have used : y ∈ t.ready := member_iff.mp inList
    cases (h.ready y).mp used with
    | inl old => rw [fresh] at old; cases old
    | inr now => exact ⟨mem,now⟩
  · rintro ⟨mem,now⟩
    exact List.mem_filter.mpr ⟨mem,member_iff.mpr ((h.ready y).mpr (.inr now))⟩

end JsProof.Test262.ModuleAncestors
