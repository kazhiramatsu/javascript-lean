import ObjectArraySortStable

/-!
An implementation-independent result for three exact numeric grades.
Linear stable bucketing agrees with the existing stable occurrence order
on arbitrary inputs. The payload need not be unique.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Ratings
open Values

inductive Grade where
  | two | three | four
  deriving DecidableEq, Repr, Lean.ToExpr

def Grade.rating : Grade → Nat
  | .two => 2
  | .three => 3
  | .four => 4

def Grade.key (g : Grade) := SortKey.numeric (-(Int.ofNat g.rating))

variable {A B : Type}

def group (grade : A → Grade) (k : Grade) : List A → List A
  | [] => []
  | x::xs => if grade x = k then x::group grade k xs else group grade k xs

def buckets (grade : A → Grade) (xs : List A) :=
  group grade .four xs ++ (group grade .three xs ++ group grade .two xs)

theorem group_key {grade : A → Grade} {k : Grade} {xs : List A} {a : A}
    (ok : a ∈ group grade k xs) : grade a = k := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [group] at ok
    split at ok
    next yes =>
      rcases List.mem_cons.mp ok with rfl | mem
      · exact yes
      · exact ih mem
    next => exact ih ok

theorem group_map (f : A → B) (grade : B → Grade) (k : Grade) (xs : List A) :
    (group (fun x => grade (f x)) k xs).map f = group grade k (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [group,List.map_cons,group]
    split
    · rw [List.map_cons,ih]
    · exact ih

theorem bucket_map (f : A → B) (grade : B → Grade) (xs : List A) :
    (buckets (fun x => grade (f x)) xs).map f = buckets grade (xs.map f) := by
  unfold buckets
  rw [List.map_append,List.map_append,group_map,group_map,group_map]

theorem insert_pass (x : Entry) (f : A → Entry) (xs : List A) (ys : List Entry)
    (later : ∀ y ∈ xs, le x.key (f y).key = false) :
    insert x (xs.map f ++ ys) = xs.map f ++ insert x ys := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.map_cons,List.cons_append,insert,later y (.head _),ite_eq_right (by decide)]
    rw [ih (fun a h => later a (.tail _ h)),List.cons_append]

theorem insert_front (x : Entry) (f : A → Entry) (xs : List A)
    (prior : ∀ y ∈ xs, le x.key (f y).key = true) :
    insert x (xs.map f) = x :: xs.map f := by
  cases xs with
  | nil => rfl
  | cons y xs => rw [List.map_cons,insert,ite_eq_left (prior y (.head _))]

theorem insert_buckets (grade : A → Grade) (f : A → Entry)
    (keys : ∀ y, (f y).key = (grade y).key) (x : A) (xs : List A) :
    insert (f x) ((buckets grade xs).map f) = (buckets grade (x::xs)).map f := by
  have key {k : Grade} {y : A} (h : y ∈ group grade k xs) : (f y).key = k.key :=
    (keys y).trans (congrArg Grade.key (group_key h))
  cases label : grade x with
  | four =>
    rw [insert_front]
    · simp only [buckets,group,label,ite_true,reduceCtorEq,ite_false,List.cons_append,List.map_cons]
    intro y _
    rw [keys,label,keys]
    cases grade y <;> rfl
  | three =>
    unfold buckets
    rw [List.map_append,insert_pass,insert_front]
    · simp only [group,label,ite_true,reduceCtorEq,ite_false,List.cons_append,
        List.map_cons,List.map_append]
    · intro y mem
      rw [keys,label]
      rcases List.mem_append.mp mem with left | right
      · rw [key left];rfl
      · rw [key right];rfl
    · intro y mem;rw [keys,label,key mem];rfl
  | two =>
    unfold buckets
    rw [List.map_append,List.map_append,insert_pass,insert_pass,insert_front]
    · simp only [group,label,ite_true,reduceCtorEq,ite_false,List.map_cons,List.map_append]
    · intro y mem;rw [keys,label,key mem];rfl
    · intro y mem;rw [keys,label,key mem];rfl
    · intro y mem;rw [keys,label,key mem];rfl

theorem order_buckets (grade : A → Grade) (f : A → Entry)
    (keys : ∀ y, (f y).key = (grade y).key) (xs : List A) :
    order (xs.map f) = (buckets grade xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,order,ih,insert_buckets grade f keys]

theorem stable_buckets (grade : A → Grade) (f : A → Entry)
    (keys : ∀ y, (f y).key = (grade y).key) {xs : List A}
    (prior : (xs.map f).Pairwise Earlier) :
    Stable (xs.map f) ((buckets grade xs).map f) :=
  (stable_iff prior).mp (order_buckets grade f keys xs)

end JsProof.Objects.ArraySort.Ratings
