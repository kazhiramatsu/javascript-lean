import ObjectRegExpGroupNames
import ObjectRegExpContext

/-! ECMA-262 (2025) §§22.2.1.9 and 22.2.2.7.2. Enumerate the
capture numbers with a given key in source order. The singleton
case compiles to a numbered reference. Its consumption is exactly
the text in that slot, or empty when the slot is not participating. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReferenceNames
open Values (Text)
open RegExpNames (Names)
open RegExpContext (Term Consumed compile)
open RegExpCore (Cursor)

def indices (name : Text) : Nat → Names → List Nat
  | _,[] => []
  | n,k :: ns =>
    if k = some name then n :: indices name (n+1) ns
    else indices name (n+1) ns

inductive NamesAt (name : Text) : Nat → Names → Nat → Prop where
  | here : NamesAt name n (some name :: ns) n
  | later : NamesAt name (n+1) ns i → NamesAt name n (x :: ns) i

theorem names_iff : i ∈ indices name n ns ↔ NamesAt name n ns i := by
  induction ns generalizing n with
  | nil => constructor <;> intro h <;> cases h
  | cons x ns ih =>
    rw [indices]
    split
    next eq =>
      subst x
      constructor
      · intro h
        cases h with
        | head => exact .here
        | tail _ mem => exact .later (ih.mp mem)
      · intro h
        cases h with
        | here => exact .head _
        | later mem => exact .tail _ (ih.mpr mem)
    next ne =>
      constructor
      · exact fun mem => .later (ih.mp mem)
      · intro h
        cases h with
        | here => exact False.elim (ne rfl)
        | later mem => exact ih.mpr mem

theorem NamesAt.range (h : NamesAt name n ns i) : n ≤ i ∧ i < n + ns.length := by
  induction h with
  | here =>
    rw [List.length_cons]
    exact ⟨Nat.le_refl _,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  | later _ ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ⟨Nat.le_trans (Nat.le_succ _) ih.1,ih.2⟩

def Single (name : Text) (ns : Names) (i : Nat) := indices name 1 ns = [i]

theorem Single.only (a : Single name ns i) :
    NamesAt name 1 ns i ∧ 1 ≤ i ∧ i ≤ ns.length ∧ ∀ j, NamesAt name 1 ns j → j = i := by
  have mem : NamesAt name 1 ns i := names_iff.mp (a.symm ▸ List.Mem.head [])
  have high := mem.range.2
  rw [Nat.add_comm] at high
  refine ⟨mem,mem.range.1,Nat.le_of_lt_succ high,?_⟩
  intro j h
  have seen := names_iff.mpr h
  rw [a] at seen
  exact List.mem_singleton.mp seen

def read (name : Text) (ns : Names) : Option Term :=
  match indices name 1 ns with
  | [i] => some (.back i)
  | _ => none

theorem read_iff : read name ns = some term ↔ ∃ i, Single name ns i ∧ term = .back i := by
  constructor
  · rw [read]
    split
    next i eq => intro h;cases h;exact ⟨i,eq,rfl⟩
    next => intro h;cases h
  · rintro ⟨i,h,rfl⟩
    rw [read,h]

theorem consumption (ok : Consumed false s x y) : x.rest = s ++ y.rest := by
  induction ok with
  | nil => rfl
  | next head same _ ih =>
    have eq := head.trans (congrArg (List.cons _) ih)
    rw [List.cons_append]
    exact eq.trans (congrArg (fun u => u :: _) (show _ = _ from Eq.symm same))

theorem reference (readName : read name ns = some term)
    (hit : compile s {} term x k = some result) :
    ∃ i y, Single name ns i ∧
      x.rest = ((x.slot i).getD []) ++ y.rest ∧
      y.index = x.index + ((x.slot i).getD []).length ∧ y.captures = x.captures ∧
      k y = some result := by
  obtain ⟨i,slot,rfl⟩ := read_iff.mp readName
  obtain ⟨y,used,last⟩ := RegExpContext.reference_iff.mp hit
  exact ⟨i,y,slot,consumption used,used.effects.2.1,used.effects.2.2,last⟩

end JsProof.Objects.RegExpReferenceNames
