import Test262LexicalDynamicState

/-!
CreateGlobalVarBinding on the empty projection of initially fresh, ordinary globals. The list of declaration keys may include repetitions. The caller chooses deletability once, at instantiation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableHoist
open Objects
open GeneratorMeta (key)

theorem put_same {g : Object} {x d} (same : g.own x = some d) : g.put x d = g := by
  obtain ⟨p,e,props⟩ := g
  induction props with
  | nil => cases same
  | cons h rest ih =>
    obtain ⟨y,v⟩ := h
    let tail : Object := ⟨p,e,rest⟩
    let add (o : Object) : Object := ⟨p,e,(y,v)::o.properties⟩
    change (if x = y then some v else tail.own x) = some d at same
    change (⟨p,e,if x = y then (y,d)::rest else (y,v)::(tail.put x d).properties⟩ : Object) = _
    by_cases eq : x = y
    · rw [ite_eq_left eq] at same ⊢
      cases same; rfl
    · rw [ite_eq_right eq] at same ⊢
      exact congrArg add (ih same)

def variableSlot (deletable : Bool) := Descriptor.data .undef true true deletable

def reserve (flag : Bool) (g : Object) (name : Key) : Object :=
  if (g.own name).isSome then g else g.put name (variableSlot flag)

theorem reserve_matches {g : Object} (ext : g.extensible = true) (flag x) :
    LexicalDynamic.declare g x flag = some (reserve flag g x) := by
  rw [LexicalDynamic.declare,reserve]
  cases g.own x with
  | none => rw [ite_eq_left ext]; rfl
  | some _ => rfl

def populate (flag : Bool) : Object → List Key → Object
  | g,[] => g
  | g,k::ks => populate flag (reserve flag g k) ks

theorem retained {g : Object} {x d} (hit : g.own x = some d) (flag ks) :
    (populate flag g ks).own x = some d := by
  induction ks generalizing g with
  | nil => exact hit
  | cons k ks ih =>
    apply ih
    rw [reserve]
    split
    · exact hit
    · rename_i missing
      have ne : x ≠ k := by
        rintro rfl
        rw [hit] at missing
        exact missing rfl
      exact (Object.own_put_other g ne _).trans hit

theorem unchanged {g : Object} {x ks} (skip : x ∉ ks) (flag) :
    (populate flag g ks).own x = g.own x := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih =>
    rw [populate,ih (fun h => skip (.tail k h)),reserve]
    split
    · rfl
    · exact Object.own_put_other g (fun eq : x = k => skip (List.mem_cons.mpr (.inl eq))) _

theorem introduced {g : Object} {x ks} (fresh : g.own x = none) (hit : x ∈ ks) (flag) :
    (populate flag g ks).own x = some (variableSlot flag) := by
  induction ks generalizing g with
  | nil => cases hit
  | cons k ks ih =>
    by_cases eq : x = k
    · subst k
      rw [populate,reserve,fresh]
      exact retained (Object.own_put ..) flag ks
    · apply ih _ (List.mem_cons.mp hit |>.resolve_left eq)
      rw [reserve]
      split
      · exact fresh
      · exact (Object.own_put_other g eq _).trans fresh

def allocate (flag : Bool) (xs : List Key) := populate flag {} xs

theorem binding_iff {flag xs x} :
    (allocate flag xs).own x = some (variableSlot flag) ↔ x ∈ xs := by
  constructor
  · intro has
    by_cases yes : x ∈ xs
    · exact yes
    · have missing : (allocate flag xs).own x = none := unchanged yes _
      cases has.symm.trans missing
  · intro hit
    exact introduced rfl hit _

theorem absent_iff {flag xs x} :
    (allocate flag xs).own x = none ↔ x ∉ xs := by
  constructor
  · intro missing has
    cases missing.symm.trans (binding_iff.mpr has)
  · intro missing
    exact unchanged missing _

end JsProof.Test262.VariableHoist
