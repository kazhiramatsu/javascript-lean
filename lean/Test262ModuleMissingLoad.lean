import Test262ModuleLink

/-!
Loading fails when the host cannot supply a requested source. A failed
bounded search alone would be insufficient evidence for this outcome.
Keep the absent name and a path of successful lookups. Any witness
excludes a completed load, irrespective of the search budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleMissing
open Modules (Table findSource requests Loads Links)

def absent (db : Table) : Nat → List String → List String → Option String
  | 0,_,_ => none
  | _+1,_,[] => none
  | n+1,seen,x::xs =>
    if seen.contains x then absent db n seen xs else
    match findSource x db with
    | none => some x
    | some (.invalid _) => none
    | some (.valid m) => absent db n (x::seen) (requests m ++ xs)

inductive Missing (db : Table) : List String → List String → String → Prop where
  | here : seen.contains x = false → findSource x db = none → Missing db seen (x::xs) x
  | skip : seen.contains x = true → Missing db seen xs y → Missing db seen (x::xs) y
  | visit : seen.contains x = false → findSource x db = some (.valid m) →
      Missing db (x::seen) (requests m ++ xs) y → Missing db seen (x::xs) y

theorem witness {db n seen todo x} (h : absent db n seen todo = some x) :
    Missing db seen todo x := by
  induction n generalizing seen todo with
  | zero => cases h
  | succ n ih =>
    cases todo with
    | nil => cases h
    | cons name rest =>
      rw [absent] at h
      cases e : seen.contains name with
      | true =>
        rw [ite_eq_left e] at h
        exact .skip e (ih h)
      | false =>
        rw [ite_eq_right (by rw [e]; decide)] at h
        cases f : findSource name db with
        | none =>
          rw [f] at h
          cases h
          exact .here e f
        | some src =>
          rw [f] at h
          cases src with
          | invalid => contradiction
          | valid => exact .visit e f (ih h)

theorem Missing.lookup {db seen todo x} (m : Missing db seen todo x) :
    findSource x db = none := by
  induction m with
  | here _ h => exact h
  | skip _ _ ih | visit _ _ _ ih => exact ih

theorem Missing.noLoad {db seen todo x} (m : Missing db seen todo x) :
    ∀ result, ¬ Loads db seen todo result := by
  induction m with
  | here fresh none =>
    intro out h
    cases h with
    | skip seen => rw [fresh] at seen; contradiction
    | failed _ hit | visit _ hit => rw [none] at hit; contradiction
  | skip seen _ ih =>
    intro out h
    cases h with
    | skip _ later => exact ih _ later
    | failed fresh | visit fresh => rw [seen] at fresh; contradiction
  | visit fresh hit _ ih =>
    intro out h
    cases h with
    | skip seen => rw [fresh] at seen; contradiction
    | failed _ bad => rw [hit] at bad; cases bad
    | visit _ other later =>
      rw [hit] at other
      cases other
      exact ih _ later

theorem Missing.noLink {db name x} (m : Missing db [] [name] x) (status) :
    ¬ Links db name status := by
  intro h
  cases h with
  | dependency _ g | validate _ g => exact m.noLoad _ g

/-- Body effects can occur only after a successful link. The host
    creates the rejection object, whose identity is arbitrary here. -/
def enter {σ α : Type} (db : Table) (name : String) (id : Nat)
    (body : σ → Except Nat α × σ) (s : σ) : Option (Except Nat α × σ) := do
  if (absent db (Modules.loadBudget db) [] [name]).isSome then return (.error id,s)
  let .ready ← Modules.link db name | none
  return body s

theorem unchanged {db name x} (miss : absent db (Modules.loadBudget db) [] [name] = some x)
    (id : Nat) (body : σ → Except Nat α × σ) (s : σ) :
    enter db name id body s = some (.error id,s) := by
  rw [enter,miss]
  rfl

end JsProof.Test262.ModuleMissing
