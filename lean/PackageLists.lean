import Syntax

/- Small elimination rules for the parser inventory. Keep the dependency
surface of the certificate limited to propositional extensionality. -/
namespace JsProof.Package.Rows

variable {α β : Type} {xs : List α} {test : α → Bool} {b : β}

theorem every (h : xs.all test = true) (a) (m : a ∈ xs) : test a = true := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases m with
    | head => exact h.1
    | tail _ t => exact ih h.2 t

theorem witness (h : xs.any test = true) : ∃ a ∈ xs, test a = true := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true] at h
    rcases h with first | rest
    · exact ⟨x,.head _,first⟩
    · obtain ⟨a,m,p⟩ := ih rest
      exact ⟨a,.tail _ m,p⟩

theorem mapped {f : α → β} (h : b ∈ xs.map f) : ∃ a ∈ xs, f a = b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.map_cons] at h
    cases h with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ t =>
      obtain ⟨a,m,e⟩ := ih t
      exact ⟨a,.tail _ m,e⟩

theorem mapMem (f : α → β) {a} (h : a ∈ xs) : f a ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem flattened {f : α → List β} (h : b ∈ xs.flatMap f) : ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.mp h with first | more
    · exact ⟨x,.head _,first⟩
    · obtain ⟨a,m,p⟩ := ih more
      exact ⟨a,.tail _ m,p⟩

private theorem loop (as bs : List String) (k : String) :
    k ∈ List.eraseDupsBy.loop (fun x y => x == y) as bs ↔ k ∈ as ∨ k ∈ bs := by
  induction as generalizing bs with
  | nil =>
    rw [List.eraseDupsBy.loop, List.mem_reverse]
    exact ⟨Or.inr,fun p => p.elim (fun z => by cases z) id⟩
  | cons a as ih =>
    rw [List.eraseDupsBy.loop]
    split
    · rename_i seen
      obtain ⟨y,m,e⟩ := witness seen
      have eq : a = y := of_decide_eq_true e
      subst y
      rw [ih]
      constructor
      · exact fun h => h.imp (.tail _) id
      · rintro (t | old)
        · cases t with
          | head => exact .inr m
          | tail _ h => exact .inl h
        · exact .inr old
    · rw [ih,List.mem_cons,List.mem_cons]
      exact ⟨fun h => h.elim (fun t => .inl (.inr t))
        (fun z => z.imp Or.inl id),fun h => h.elim
        (fun z => z.elim (fun e => .inr (.inl e)) Or.inl)
        (fun t => .inr (.inr t))⟩

theorem dedup {ss : List String} {k : String} : k ∈ ss.eraseDups ↔ k ∈ ss := by
  rw [List.eraseDups,List.eraseDupsBy,loop]
  exact ⟨fun h => h.elim id (fun z => by cases z), Or.inl⟩

theorem found {o : Option α} (h : o.isSome = true) : ∃ a, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a,rfl⟩

end JsProof.Package.Rows
