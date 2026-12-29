import Test262ModuleSyncReady

/-!
GatherAsynchronousTransitiveDependencies for cyclic JavaScript records
without a stored abrupt completion. Walk depth first and keep the first
occurrence at a suspension, an unfinished component, or a back edge.
Use the same inspection as ReadyForSyncExecution. Successful finite
derivations yield a unique first-occurrence list, independent of fuel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleFrontier
open ModuleSync

def walk (g : Inputs) : Nat → List String → List String → Option (List String)
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,seen,x::xs =>
    match inspect g seen x with
    | none => none
    | some .skip => walk g fuel seen xs
    | some .block => (walk g fuel (x::seen) xs).map (x :: ·)
    | some (.inspect deps) => walk g fuel (x::seen) (deps ++ xs)

inductive Gathers (g : Inputs) : List String → List String → List String → Prop where
  | done : Gathers g seen [] []
  | skip : inspect g seen x = some .skip → Gathers g seen xs out →
      Gathers g seen (x::xs) out
  | retain : inspect g seen x = some .block → Gathers g (x::seen) xs out →
      Gathers g seen (x::xs) (x::out)
  | visit : inspect g seen x = some (.inspect deps) → Gathers g (x::seen) (deps ++ xs) out →
      Gathers g seen (x::xs) out

theorem walked {g fuel seen todo out} (h : walk g fuel seen todo = some out) :
    Gathers g seen todo out := by
  induction fuel generalizing seen todo out with
  | zero => cases h
  | succ n ih =>
    cases todo with
    | nil => cases h; exact .done
    | cons x xs =>
      rw [walk] at h
      cases t : inspect g seen x with
      | none => rw [t] at h; contradiction
      | some d =>
        rw [t] at h
        cases d with
        | skip => exact .skip t (ih h)
        | inspect deps => exact .visit t (ih h)
        | block =>
          cases u : walk g n (x::seen) xs with
          | none => rw [u] at h; contradiction
          | some ys => rw [u] at h; cases h; exact .retain t (ih u)

theorem Gathers.unique {g seen todo a b} (left : Gathers g seen todo a)
    (right : Gathers g seen todo b) : a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | skip h _ ih =>
    cases right with
    | skip _ t => exact ih t
    | retain s _ | visit s _ => rw [h] at s; cases s
  | retain h _ ih =>
    cases right with
    | retain _ t => rw [ih t]
    | skip s _ | visit s _ => rw [h] at s; cases s
  | visit h _ ih =>
    cases right with
    | visit s t => rw [h] at s; cases s; exact ih t
    | skip s _ | retain s _ => rw [h] at s; cases s

theorem Gathers.checked {g seen todo out} (h : Gathers g seen todo out) :
    Checks g seen todo out.isEmpty := by
  induction h with
  | done => exact .done
  | skip t _ ih => exact .skip t ih
  | visit t _ ih => exact .visit t ih
  | retain t _ _ => exact .blocked t

theorem Gathers.empty_iff {g seen todo out} (h : Gathers g seen todo out) :
    out = [] ↔ Checks g seen todo true := by
  constructor
  · intro same
    cases same
    exact h.checked
  · intro pass
    have empty := h.checked.unique pass
    cases out with
    | nil => rfl
    | cons => cases empty

theorem contains {x : String} {xs : List String} (h : x ∈ xs) : xs.contains x = true := by
  induction h with
  | head =>
    have r : (x == x) = true := @decide_eq_true (x = x) (String.decEq x x) rfl
    rw [List.contains_cons,r]
    rfl
  | tail _ _ ih =>
    rw [List.contains_cons,ih,Bool.or_true]

theorem Gathers.avoids {g seen todo out} (h : Gathers g seen todo out)
    {x} (old : x ∈ seen) : x ∉ out := by
  induction h with
  | done => intro hit; cases hit
  | skip _ _ ih => exact ih old
  | visit _ _ ih => exact ih (.tail _ old)
  | @retain seen y ys out atY _ ih =>
    intro mem
    cases mem with
    | tail _ m => exact ih (.tail _ old) m
    | head =>
      have found : seen.contains x = true := contains old
      unfold inspect at atY
      rw [found] at atY
      cases atY

theorem Gathers.once {g seen todo out} (h : Gathers g seen todo out) : out.Nodup := by
  induction h with
  | done => exact .nil
  | skip _ _ ih | visit _ _ ih => exact ih
  | retain _ tail ih => exact List.nodup_cons.mpr ⟨tail.avoids (.head _),ih⟩

def gather (g : Inputs) (name : String) :=
  walk g (Modules.loadBudget g.db) [] [name]

end JsProof.Test262.ModuleFrontier
