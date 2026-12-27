import Test262PromiseBarrierSyntax

/-!
An empty slot is the unique writable state for its index. The answer itself can contain undefined. A read from an unallocated index instead returns none, and a failed write is not a completion event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
abbrev Cells := List (Option Answer)

def holes : Cells → Nat
  | [] => 0
  | none :: xs => holes xs + 1
  | some _ :: xs => holes xs

def slot : Cells → Nat → Option (Option Answer)
  | [],_ => none
  | v :: _,0 => some v
  | _ :: xs,i+1 => slot xs i

def fill : Cells → Nat → Answer → Option Cells
  | [],_,_ => none
  | none :: xs,0,v => some (some v :: xs)
  | some _ :: _,0,_ => none
  | x :: xs,i+1,v => do
    let more ← fill xs i v
    return x :: more

def collect : Cells → Option (List Answer)
  | [] => some []
  | none :: _ => none
  | some v :: xs => do
    let more ← collect xs
    return v :: more

theorem holes_append (xs : Cells) : holes (xs ++ [none]) = holes xs + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,holes,ih]

theorem slot_append {xs : Cells} {i : Nat} {x : Option Answer} (old : slot xs i = some x) :
    slot (xs ++ [none]) i = some x := by
  induction xs generalizing i with
  | nil => cases old
  | cons y xs ih =>
    cases i with
    | zero => exact old
    | succ i => exact ih old

theorem slot_fresh (xs : Cells) : slot (xs ++ [none]) xs.length = some none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem fill_exists {xs : Cells} {i : Nat} (v : Answer) :
    (∃ ys, fill xs i v = some ys) ↔ slot xs i = some none := by
  induction xs generalizing i with
  | nil => constructor
           · rintro ⟨_,h⟩; cases h
           · intro h; cases h
  | cons y xs ih =>
    cases i with
    | zero =>
      cases y with
      | none => exact ⟨fun _ => rfl,fun _ => ⟨_,rfl⟩⟩
      | some => constructor
                · rintro ⟨_,h⟩; cases h
                · intro h; cases h
    | succ i =>
      change _ ↔ slot xs i = some none
      rw [← ih]
      cases h : fill xs i v with
      | none =>
        constructor
        · rintro ⟨_,p⟩; simp [fill,h] at p
        · rintro ⟨_,p⟩; cases p
      | some ys => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨y :: ys,by simp [fill,h]⟩⟩

structure Committed (xs ys : Cells) (i : Nat) (v : Answer) : Prop where
  count : holes xs = holes ys + 1
  size : ys.length = xs.length
  empty : slot xs i = some none
  write : slot ys i = some (some v)
  preserved : ∀ j, j ≠ i → slot ys j = slot xs j

theorem committed {xs ys : Cells} {i : Nat} {v : Answer} (h : fill xs i v = some ys) :
    Committed xs ys i v := by
  induction xs generalizing i ys with
  | nil => cases h
  | cons y xs ih =>
    cases i with
    | zero =>
      cases y with
      | some => cases h
      | none =>
        cases h
        refine ⟨rfl,rfl,rfl,rfl,?_⟩
        intro j ne
        cases j with
        | zero => exact False.elim (ne rfl)
        | succ => rfl
    | succ i =>
      cases p : fill xs i v with
      | none => simp [fill,p] at h
      | some zs =>
        simp [fill,p] at h
        subst ys
        have sub := ih p
        refine ⟨?_,?_,sub.empty,sub.write,?_⟩
        · cases y <;> simp only [holes,sub.count]
        · rw [List.length_cons,List.length_cons,sub.size]
        · intro j ne
          cases j with
          | zero => rfl
          | succ j => exact sub.preserved j (fun eq => ne (congrArg Nat.succ eq))

theorem Committed.stable {xs ys : Cells} {i j : Nat} {v z : Answer}
    (w : Committed xs ys i v) (read : slot xs j = some (some z)) :
    slot ys j = some (some z) := by
  have ne : j ≠ i := by intro e; subst j; rw [w.empty] at read; cases read
  exact (w.preserved j ne).trans read

theorem collect_iff {xs : Cells} {out : List Answer} :
    collect xs = some out ↔ xs = out.map some := by
  induction xs generalizing out with
  | nil =>
    cases out <;> simp [collect]
  | cons x xs ih =>
    cases x with
    | none => cases out <;> simp [collect]
    | some v =>
      cases p : collect xs with
      | none =>
        constructor
        · intro h; simp [collect,p] at h
        · intro e
          cases out with
          | nil => cases e
          | cons y ys =>
            have tail : xs = ys.map some := (List.cons.inj e).2
            have bad := ih.mpr tail
            rw [p] at bad
            cases bad
      | some ys =>
        constructor
        · intro h
          simp [collect,p] at h
          subst out
          exact congrArg (List.cons (some v)) (ih.mp p)
        · intro e
          cases out with
          | nil => cases e
          | cons y zs =>
            have bad := ih.mpr (List.cons.inj e).2
            rw [p] at bad
            cases bad
            cases (List.cons.inj e).1
            simp [collect,p]

theorem holes_zero (xs : Cells) : holes xs = 0 ↔ ∃ ys, collect xs = some ys := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨[],rfl⟩,fun _ => rfl⟩
  | cons x xs ih =>
    cases x with
    | none => constructor
              · intro h; cases h
              · rintro ⟨_,h⟩; cases h
    | some v =>
      constructor
      · intro h
        obtain ⟨ys,p⟩ := ih.mp h
        exact ⟨v :: ys,by simp [collect,p]⟩
      · rintro ⟨ys,p⟩
        cases e : collect xs with
        | none => simp [collect,e] at p
        | some zs => exact ih.mpr ⟨zs,e⟩

end JsProof.Test262.PromiseBarrier
