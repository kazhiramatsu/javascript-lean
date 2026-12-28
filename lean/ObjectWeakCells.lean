import ObjectKeyedKey

/-!
ECMA-262 2025 §§9.9, 9.13, 26.2.3.2–3. The target is the sole
field cleared by optional collection. A removed cell is distinct from
a cell with an empty target. Neither form of token registration is
identified by source spelling or symbol description.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Weak
open Values

open Keyed (eligible Registered)

structure Cell where
  target : Option Value
  held : Value
  token : Option Value

def Cell.visible (x : Cell) := (x.held,x.token)

def Cell.matches (x : Cell) (v : Value) : Bool := decide (x.token = some v)

def Cell.clear (dead : Value → Bool) (x : Cell) : Cell :=
  {x with target := x.target.filter fun v => !(dead v)}

def entry (target held token : Value) : Cell :=
  ⟨some target,held,if token = .undef then none else some token⟩

def permitted (registered : Registered) (target held token : Value) : Bool :=
  eligible registered target && decide (target ≠ held) &&
    (eligible registered token || decide (token = .undef))

def prune (v : Value) : List Cell → Bool × List Cell
  | [] => (false,[])
  | x::xs =>
    let rest := prune v xs
    if x.matches v then (true,rest.2) else (rest.1,x::rest.2)

variable {v target held token : Value} {registered : Registered} {xs ys : List Cell}

theorem permitted_iff : permitted registered target held token = true ↔
    eligible registered target = true ∧ target ≠ held ∧
    (eligible registered token = true ∨ token = .undef) := by
  rw [permitted,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,and_assoc]

theorem self_forbidden (registered : Registered) (target token : Value) :
    permitted registered target target token = false := by
  rw [permitted,decide_eq_false (fun h : target ≠ target => h rfl),Bool.and_false,Bool.false_and]

theorem optional_token (target held : Value) : (entry target held .undef).token = none := by
  rw [entry,ite_eq_left rfl]

theorem same_token (ok : eligible registered target = true) (diff : target ≠ held) :
    permitted registered target held target = true :=
  permitted_iff.mpr ⟨ok,diff,.inl ok⟩

theorem prune_found (v : Value) (xs : List Cell) :
    (prune v xs).1 = true ↔ ∃ x, x ∈ xs ∧ x.token = some v := by
  induction xs with
  | nil =>
    constructor
    · intro h;cases h
    · rintro ⟨_,h,_⟩;cases h
  | cons x xs ih =>
    rw [prune]
    dsimp only
    split
    next found =>
      exact ⟨fun _ => ⟨x,.head _,of_decide_eq_true found⟩,fun _ => rfl⟩
    next missed =>
      constructor
      · intro ok
        obtain ⟨y,mem,key⟩ := ih.mp ok
        exact ⟨y,.tail _ mem,key⟩
      · rintro ⟨y,mem,key⟩
        cases mem with
        | head => exact False.elim (missed (decide_eq_true key))
        | tail _ h => exact ih.mpr ⟨y,h,key⟩

theorem prune_retained (x : Cell) (v : Value) (xs : List Cell) :
    x ∈ (prune v xs).2 ↔ x ∈ xs ∧ x.token ≠ some v := by
  induction xs with
  | nil =>
    exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | cons y ys ih =>
    rw [prune]
    dsimp only
    split
    next found =>
      constructor
      · intro h
        exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨mem,ne⟩
        cases mem with
        | head => exact False.elim (ne (of_decide_eq_true found))
        | tail _ h => exact ih.mpr ⟨h,ne⟩
    next missed =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _,fun eq => missed (decide_eq_true eq)⟩
        | tail _ h => exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨mem,ne⟩
        cases mem with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih.mpr ⟨h,ne⟩)

theorem prune_twice (v : Value) (xs : List Cell) :
    (prune v (prune v xs).2).1 = false := by
  cases h : (prune v (prune v xs).2).1 with
  | false => rfl
  | true =>
    obtain ⟨x,mem,key⟩ := (prune_found _ _).mp h
    exact False.elim (((prune_retained _ _ _).mp mem).2 key)

theorem visible_clear (dead : Value → Bool) (xs : List Cell) :
    (xs.map (Cell.clear dead)).map Cell.visible = xs.map Cell.visible := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.map_cons,List.map_cons,ih];rfl

theorem visible_prune (v : Value)
    (eq : xs.map Cell.visible = ys.map Cell.visible) :
    (prune v xs).1 = (prune v ys).1 ∧
    (prune v xs).2.map Cell.visible = (prune v ys).2.map Cell.visible := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons => cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨a,b⟩ := ih tail
      have test : x.matches v = y.matches v := by
        have token : x.token = y.token := congrArg Prod.snd head
        rw [Cell.matches,Cell.matches,token]
      rw [prune,prune]
      dsimp only
      rw [test]
      split
      · exact ⟨rfl,b⟩
      · refine ⟨a,?_⟩
        dsimp only
        rw [List.map_cons,List.map_cons,head,b]

theorem prune_after_sweep (dead : Value → Bool) (v : Value) (xs : List Cell) :
    (prune v (xs.map (Cell.clear dead))).1 = (prune v xs).1 :=
  (visible_prune v (visible_clear dead xs)).1

end JsProof.Objects.Weak
