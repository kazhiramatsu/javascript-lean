import Test262ForOfRead

/-!
A finite generator drives the shared ForOf engine. A projected
body records an observation and carries the correct completion value
for the last expression statement. The last next call completes it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
structure Log (α : Type) where
  events : List α := []
  count : Nat := 0

variable {α : Type}

def Log.push (s : Log α) (x : α) : Log α :=
  ⟨s.events ++ [x],s.count+1⟩

def observe (mark : Scalar → α) (carry : Nat → Scalar) : Body (Log α) :=
  fun x _ s => (.normal (some (carry s.count)),s.push (mark x))

def ready (open_ : Bool) (xs : List Scalar) : Cursor :=
  if open_ then { stage := .suspended,code := ⟨xs,none,false⟩,opened := 1 }
  else .start ⟨xs,none,false⟩

def completed : Cursor := { stage := .completed,code := ⟨[],none,false⟩,opened := 1 }

def last (carry : Nat → Scalar) : Nat → Scalar → List Scalar → Scalar
  | _,v,[] => v
  | n,_,_::xs => last carry (n+1) (carry n) xs

def finish (mark : Scalar → α) (carry : Nat → Scalar) (s : Log α) (v : Scalar)
    (xs : List Scalar) : Final (Client (Log α)) :=
  ⟨.exhausted,.normal (some (last carry s.count v xs)),
    ⟨completed,⟨s.events ++ xs.map mark,s.count+xs.length⟩⟩⟩

theorem visits (mark : Scalar → α) (carry : Nat → Scalar) (xs : List Scalar)
    (open_ : Bool) (s : Log α) (v : Scalar) :
    Execution (generator (observe mark carry)) [] (xs.length+1) v
      ⟨ready open_ xs,s⟩ (finish mark carry s v xs) := by
  induction xs generalizing open_ s v with
  | nil =>
    unfold finish
    rw [List.map_nil,List.append_nil]
    cases open_ <;> exact .halt rfl
  | cons x xs ih =>
    have rest := ih true (s.push (mark x)) (carry s.count)
    have unfoldFinish : finish mark carry s v (x::xs) =
        finish mark carry (s.push (mark x)) (carry s.count) xs := by
      dsimp only [finish,Log.push,last]
      rw [List.map_cons,List.length_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]
      rfl
    rw [unfoldFinish]
    cases open_ <;> exact .more rfl rest

def execute (mark : Scalar → α) (carry : Nat → Scalar) (xs : List Scalar) :=
  run (observe mark carry) ⟨xs,none,false⟩ {}

theorem execute_exact (mark : Scalar → α) (carry : Nat → Scalar) (xs) :
    execute mark carry xs = some (finish mark carry {} .undef xs) :=
  (visits mark carry xs false {} .undef).replay (Nat.le_refl _)

def incremented (n : Nat) : Scalar := .num n

def ordinary (xs : List Scalar) : Option (List Scalar) := do
  let out ← execute id incremented xs
  pure out.state.localState.events

theorem unchanged (xs : List Scalar) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem ordinary_exact (xs : List Scalar) : ordinary xs = some xs := by
  rw [ordinary,execute_exact]
  change some (List.map id xs) = _
  rw [unchanged]

end JsProof.Test262.ForOf.Sequence
