import FlowClassEventsRead

/-! Evaluate the optional map in order. Use the actual tail-recursive
    accumulator of List.mapM to avoid a monadic extensionality premise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Query
variable {A B W : Type}

private def walk (f : A → Option B) : List A → Option (List B)
  | [] => some []
  | x::xs => do return (← f x)::(← walk f xs)

private theorem loop (f : A → Option B) (xs : List A) (acc : List B) :
    List.mapM.loop f xs acc = (walk f xs).map fun ys => acc.reverse ++ ys := by
  induction xs generalizing acc with
  | nil => rw [List.mapM.loop,walk,Option.map_some,List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.mapM.loop,walk]
    cases eq : f x with
    | none => rfl
    | some y =>
      change List.mapM.loop f xs (y::acc) = _
      rw [ih]
      cases walk f xs with
      | none => rfl
      | some ys =>
        rw [Option.map_some,List.reverse_cons,List.append_assoc]
        rfl

private theorem mapped (f : A → Option B) (xs : List A) :
    xs.mapM f = walk f xs := by
  rw [List.mapM,loop]
  cases walk f xs <;> rfl

theorem option_cons (f : A → Option B) (x : A) (xs : List A) :
    (x::xs).mapM f = (do return (← f x)::(← xs.mapM f)) := by
  rw [mapped,walk,mapped]

theorem map_length {f : A → Option B} {xs : List A} {ys : List B} (eq : xs.mapM f = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases eq; rfl
  | cons x xs ih =>
    rw [option_cons] at eq
    cases first : f x with
    | none => rw [first] at eq; cases eq
    | some y =>
      rw [first] at eq
      dsimp only [Option.bind_eq_bind,Option.bind_some] at eq
      cases tail : xs.mapM f with
      | none => rw [tail] at eq; cases eq
      | some rest =>
        rw [tail] at eq
        cases eq
        exact congrArg Nat.succ (ih tail)

theorem mapped_reads {f : A → Option B} {op : A → Code W B} {s : W}
    (one : ∀ x, Reads s (op x) (f x)) (xs : List A) :
    Reads s (Events.compile op xs) (xs.mapM f) :=
  read_all one rfl (option_cons f) xs

end JsProof.Flow.Linear.Query
