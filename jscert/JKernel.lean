import JRules
namespace JsProof.JSCert
variable {m : Model}
inductive Derives (m : Model) : Goal m.D → Prop where
  | infer : Applies m g xs → (∀ x ∈ xs, Derives m x) → Derives m g

variable {g x y : Goal m.D}
theorem leaf (r : Applies m g []) : Derives m g :=
  .infer r (by simp)
theorem one (r : Applies m g [x]) (a : Derives m x) : Derives m g :=
  .infer r (by simpa using a)
theorem two (r : Applies m g [x,y]) (a : Derives m x) (b : Derives m y) :
    Derives m g :=
  .infer r (by simpa using And.intro a b)

def Closed (m : Model) (P : Goal m.D → Prop) :=
  ∀ {g xs}, Applies m g xs → (∀ x ∈ xs, P x) → P g

theorem least {P : Goal m.D → Prop} (h : Closed m P) (d : Derives m g) : P g := by
  induction d with
  | infer r _ ih => exact h r ih

def Bounded (m : Model) : Nat → Goal m.D → Prop
  | 0, _ => False
  | n+1, g => ∃ xs, Applies m g xs ∧ ∀ x ∈ xs, Bounded m n x

theorem pad {n k} (a : Bounded m n g) (le : n ≤ k) : Bounded m k g := by
  induction n generalizing k g with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨xs,p,q⟩ := a
      exact ⟨xs,p,fun x h => ih (q x h) (by omega)⟩

theorem common (xs : List (Goal m.D))
    (h : ∀ x ∈ xs, ∃ n, Bounded m n x) : ∃ n, ∀ x ∈ xs, Bounded m n x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,hn⟩ := h x (.head _)
    obtain ⟨k,hk⟩ := ih (fun y a => h y (.tail _ a))
    refine ⟨max n k,?_⟩
    intro y hy
    cases hy with
    | head => exact pad hn (by omega)
    | tail _ a => exact pad (hk _ a) (by omega)

theorem finite_iff : Derives m g ↔ ∃ n, Bounded m n g := by
  constructor
  · intro a
    induction a with
    | @infer g xs p _ ih =>
      obtain ⟨n,f⟩ := common xs ih
      exact ⟨n+1,xs,p,f⟩
  · rintro ⟨n,a⟩
    induction n generalizing g with
    | zero => contradiction
    | succ n ih =>
      obtain ⟨xs,p,q⟩ := a
      exact .infer p fun x hx => ih (q x hx)

-- A local obligation on one rule extends to all finite derivations.
theorem transport {m' : Model} (f : Goal m.D → Goal m'.D)
    (lift : ∀ {r xs}, Applies m r xs → Applies m' (f r) (xs.map f))
    (d : Derives m g) : Derives m' (f g) := by
  induction d with
  | infer a _ ih =>
    apply Derives.infer (lift a)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ih x hx
end JsProof.JSCert
