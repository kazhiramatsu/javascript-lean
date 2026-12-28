import ObjectRegExpEntry

/-! A non-Unicode character class consumes exactly one UTF-16 code
unit on success. Enumerating all matching suffixes gives the same
first hit as a fresh non-sticky search with or without the global flag.
The remaining hits start at the match end, including after retries. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSweep
open Values (Text Number)
open RegExpCore (Code Class initial Hit Scanned last)
open ArraySearch (limit length_nat)

def code (c : Class) (global : Bool) : Code := ⟨.one c,0,global,false,false⟩

def hit (i u : Nat) (xs : Text) : Hit := ⟨initial i (u::xs),initial (i+1) xs⟩

def sweep (c : Class) (i : Nat) : Text → List Hit
  | [] => []
  | u :: xs =>
    if c.accepts false u then hit i u xs :: sweep c (i+1) xs else sweep c (i+1) xs

def count (c : Class) : Text → Nat
  | [] => 0
  | u :: xs => if c.accepts false u then (count c xs)+1 else count c xs

variable {c : Class} {i u : Nat} {s xs : Text} {a : Hit} {rest : List Hit}

theorem counted (c : Class) (s : Text) (i : Nat) : (sweep c i s).length = count c s := by
  induction s generalizing i with
  | nil => rfl
  | cons u xs ih =>
    rw [sweep,count]
    split
    · exact congrArg Nat.succ (ih _)
    · exact ih _

theorem bounded (c : Class) (s : Text) : count c s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    rw [count]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem total : count c s = s.length ↔ ∀ u ∈ s, c.accepts false u = true := by
  induction s with
  | nil => exact ⟨fun _ _ m => (by cases m),fun _ => rfl⟩
  | cons u xs ih =>
    rw [count]
    split
    next yes =>
      constructor
      · intro eq v m
        cases m with
        | head => exact yes
        | tail _ n => exact ih.mp (Nat.succ.inj eq) v n
      · exact fun all => congrArg Nat.succ (ih.mpr (fun v m => all v (.tail _ m)))
    next no =>
      exact ⟨fun eq => False.elim (Nat.not_succ_le_self xs.length
        (Nat.le_trans (Nat.le_of_eq eq.symm) (bounded c xs))),
        fun all => False.elim (no (all u (.head _)))⟩

theorem head (c : Class) (g : Bool) (i : Nat) (xs : Text) :
    Scanned (code c g) i xs (sweep c i xs).head? := by
  induction xs generalizing i with
  | nil => exact .exhausted rfl
  | cons u xs ih =>
    rw [sweep]
    split
    next yes =>
      apply Scanned.found (z := initial (i+1) xs)
      change (if c.accepts false u then _ else none) = _
      rw [ite_eq_left yes];rfl
    next no =>
      refine .retry ?_ rfl (ih _)
      change (if c.accepts false u then _ else none) = _
      exact ite_eq_right no

theorem one (ok : sweep c i xs = a :: rest) :
    ∃ j v tail, i ≤ j ∧ j + (v::tail).length = i + xs.length ∧
      xs.drop (j-i) = v::tail ∧ c.accepts false v = true ∧
      a = hit j v tail ∧ sweep c (j+1) tail = rest := by
  induction xs generalizing i with
  | nil => cases ok
  | cons u xs ih =>
    rw [sweep] at ok
    split at ok
    next yes =>
      cases ok
      exact ⟨i,u,xs,Nat.le_refl _,rfl,by rw [Nat.sub_self];rfl,yes,rfl,rfl⟩
    next =>
      obtain ⟨j,v,tail,lt,size,drop,yes,eq,more⟩ := ih ok
      have step : j-i = j-(i+1)+1 := Nat.sub_eq_of_eq_add
        (by rw [Nat.add_assoc,Nat.add_comm 1];exact (Nat.sub_add_cancel lt).symm)
      refine ⟨j,v,tail,Nat.le_of_succ_le lt,?_,?_,yes,eq,more⟩
      · rw [size,List.length_cons,Nat.succ_add,Nat.add_succ]
      · rw [step,List.drop_succ_cons,drop]

theorem plain (c : Class) (s : Text) (n : Number) :
    (code c false).Selected s n (sweep c 0 s).head? := by
  change (if 0 ≤ s.length then Scanned _ 0 s _ else _)
  rw [ite_eq_left (Nat.zero_le _)]
  exact head ..

theorem stateful (small : s.length ≤ limit) (start : i ≤ s.length) (c : Class) :
    (code c true).Selected s (.ofNat i) (sweep c i (s.drop i)).head? := by
  have first : (code c true).start (.ofNat i) = i := length_nat (Nat.le_trans start small)
  unfold Code.Selected
  dsimp only
  rw [first,ite_eq_left start]
  exact head ..

end JsProof.Objects.RegExpSweep
