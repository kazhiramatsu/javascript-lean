import Test262HarnessDeepPlan

/-!
The Test262 helper tentatively records an object pair in both directions before comparing descendants. Re-entry returns that value. The final record shadows the optimistic one even on failure. A failing member prevents comparison of later members.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev Cache := List (ObjectId × ObjectId × Bool)

def memo (i j : ObjectId) : Cache → Option Bool
  | [] => none
  | (a,b,answer)::more =>
    if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then some answer else memo i j more

theorem reversed (i j : ObjectId) (c : Cache) : memo j i c = memo i j c := by
  induction c with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨a,b,v⟩ := p
    rw [memo,memo,ih]
    by_cases same : (a = j ∧ b = i) ∨ (a = i ∧ b = j)
    · rw [ite_eq_left same,ite_eq_left same.symm]
    · have ne : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := fun h => same h.symm
      rw [ite_eq_right same,ite_eq_right ne]

theorem remember (i j b c) :
    memo i j ((i,j,b)::c) = some b ∧ memo j i ((i,j,b)::c) = some b := by
  rw [reversed i j,memo,ite_eq_left (Or.inl ⟨rfl,rfl⟩)]
  exact ⟨rfl,rfl⟩

inductive Plan where
  | final (answer : Bool)
  | inspect (i j : Nat) (pairs : List Pair)

def classify (s : Store) (cache : Cache) : View → View → Option Plan
  | .optional x,.optional y => some (.final (HarnessSelf.equal x y))
  | .scalar x,.scalar y => some (.final (scalar x y))
  | .object i a,.object j b => do
    match memo i j cache with
    | some c => pure (.final c)
    | none => pure (.inspect i j (← opening s i j a b))
  | _,_ => some (.final false)

def plan (s : Store) (cache : Cache) : Pair → Option Plan
  | .unequal => some (.final false)
  | .values a b => do classify s cache (← view s a) (← view s b)

theorem repeated {s a b i j u v cache result}
    (left : view s a = some (.object i u)) (right : view s b = some (.object j v))
    (known : memo i j cache = some result) :
    plan s cache (.values a b) = some (.final result) := by
  rw [plan,left]
  change (view s b >>= fun y => classify s cache (.object i u) y) = _
  rw [right]
  change classify s cache (.object i u) (.object j v) = _
  rw [classify,known]; rfl

abbrev Reply := Bool × Cache
abbrev Compare := Cache → Pair → Option Reply

def sequence (compare : Compare) : Cache → List Pair → Option Reply
  | cache,[] => some (true,cache)
  | cache,x::xs => do
    let (pass,t) ← compare cache x
    if pass then sequence compare t xs else pure (false,t)

def compare (s : Store) : Nat → Compare
  | 0,_,_ => none
  | n+1,cache,x => do
    match ← plan s cache x with
    | .final b => pure (b,cache)
    | .inspect i j children =>
      let (b,t) ← sequence (compare s n) ((i,j,true)::cache) children
      pure (b,(i,j,b)::t)

inductive Compared (s : Store) : Nat → Cache → Pair → Reply → Prop where
  | direct (found : plan s cache x = some (.final b)) :
      Compared s (n+1) cache x (b,cache)
  | nested (openPair : plan s cache x = some (.inspect i j children))
      (others : sequence (compare s n) ((i,j,true)::cache) children = some (b,t))
      (result : memo i j ((i,j,b)::t) = some b) :
      Compared s (n+1) cache x (b,(i,j,b)::t)

theorem compared_iff {s n cache x reply} : compare s n cache x = some reply ↔
    Compared s n cache x reply := by
  constructor
  · intro ok
    cases n with
    | zero => cases ok
    | succ n =>
      obtain ⟨p,checked,last⟩ := Assign.bind_some_iff.mp ok
      cases p with
      | final b => cases last;exact .direct checked
      | inspect i j children =>
        obtain ⟨⟨b,t⟩,next,done⟩ := Assign.bind_some_iff.mp last
        cases done
        exact .nested checked next (remember _ _ _ _).1
  · intro rule
    cases rule with
    | direct eq => rw [compare,eq];rfl
    | nested found others =>
      rw [compare,found]
      exact Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr ⟨_,others,rfl⟩⟩

inductive ComparedAll (s : Store) (n : Nat) : Cache → List Pair → Reply → Prop where
  | nil : ComparedAll s n c [] (true,c)
  | stop : Compared s n c x (false,t) → ComparedAll s n c (x::xs) (false,t)
  | next : Compared s n c x (true,t) → ComparedAll s n t xs result →
      ComparedAll s n c (x::xs) result

theorem compared_all {s n c xs reply} (ok : sequence (compare s n) c xs = some reply) :
    ComparedAll s n c xs reply := by
  induction xs generalizing c with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨⟨v,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | false => cases rest;exact .stop (compared_iff.mp hit)
    | true => exact .next (compared_iff.mp hit) (ih rest)

theorem cycle {s n a b i j x y c}
    (left : view s a = some (.object i x)) (right : view s b = some (.object j y)) :
    compare s (n+1) ((i,j,true)::c) (.values b a) = some (true,(i,j,true)::c) := by
  exact compared_iff.mpr (.direct (repeated right left (remember _ _ _ _).2))

end JsProof.Test262.HarnessDeep
