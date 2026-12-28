import ObjectArgumentsMap

/-!
Parameter-map selection for simple formals in §10.4.4.7. Consider
the last occurrence in the entire parameter list first. A later formal
blocks an earlier alias even when it has no actual argument. The map
and visible own descriptors are separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arguments.Selection
open Values

def later (x : String) : List String → Bool
  | [] => false
  | y::ys => decide (x = y) || later x ys

def duplicate : List String → Bool
  | [] => false
  | x::xs => later x xs || duplicate xs

def linked (strict : Bool) (actual : Nat) (xs : List String) (i : Nat) : Bool :=
  if strict || decide (actual ≤ i) then false
  else match xs.drop i with
    | [] => false
    | x::tail => !later x tail

theorem later_iff {x xs} : later x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | cons y ys ih => rw [later,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

theorem later_false {x xs} : later x xs = false ↔ x ∉ xs := by
  constructor
  · intro off present
    rw [later_iff.mpr present] at off
    cases off
  · intro absent
    exact Bool.eq_false_iff.mpr (fun on => absent (later_iff.mp on))

theorem unique {xs} : duplicate xs = false ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih => rw [duplicate,Bool.or_eq_false_iff,later_false,ih,List.nodup_cons]

theorem selected {strict actual xs i} :
    linked strict actual xs i = true ↔
    strict = false ∧ i < actual ∧ ∃ x tail, xs.drop i = x::tail ∧ x ∉ tail := by
  unfold linked
  split
  next off =>
    constructor
    · intro e;cases e
    · rintro ⟨rfl,lt,_⟩
      have no : decide (actual ≤ i) = false := decide_eq_false (Nat.not_le_of_lt lt)
      rw [no] at off
      cases off
  next on =>
    have both := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr on)
    have lt := Nat.lt_of_not_ge (of_decide_eq_false both.2)
    cases region : xs.drop i with
    | nil =>
      constructor
      · intro e;cases e
      · rintro ⟨_,_,_,_,e,_⟩;cases e
    | cons x tail =>
      constructor
      · intro good
        have absent : later x tail = false := by
          cases checked : later x tail with
          | false => rfl
          | true => dsimp only at good;rw [checked] at good;cases good
        exact ⟨both.1,lt,x,tail,rfl,later_false.mp absent⟩
      · rintro ⟨_,_,_,_,e,h⟩
        cases e
        dsimp only
        rw [later_false.mpr h]
        rfl

theorem strict (n : Nat) (params : List String) (i : Nat) :
    linked true n params i = false := rfl

theorem duplicate_last (x : String) :
    linked false 1 [x,x] 0 = false ∧ linked false 2 [x,x] 0 = false ∧
    linked false 2 [x,x] 1 = true := by
  simp only [linked,later,List.drop_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem initial {args : List Value} {i : Nat} {v : Value} (proto : ObjectId)
    (size : args.length ≤ Arrays.maxLength) (small : i < Arrays.maxLength)
    (actual : atIndex args i = some v) (strict : Bool) (params : List String) :
    let b : Binding := ⟨v,linked strict args.length params i⟩
    let slot := (visible proto args).own (Assign.indexKey i)
    b.coherent slot ∧ b.sync slot = b := by
  have hit := initial_index proto args i size small
  rw [actual] at hit
  have coherent : (Binding.mk v (linked strict args.length params i)).coherent
      ((visible proto args).own (Assign.indexKey i)) := fun _ => ⟨true,true,hit⟩
  exact ⟨coherent,sync_unchanged coherent⟩

end JsProof.Objects.Arguments.Selection
