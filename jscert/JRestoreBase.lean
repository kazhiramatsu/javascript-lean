import JRestoreContext

/-! A reply index is the one datum lost by erasing a judgment. It
must be consistent at each shared parent/child boundary. The labels
below contain raw data, not a typed term or a typed derivation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

abbrev Mark := Option Ty × Goal T

def index : Judgment → Option Ty
  | .spec (r := r) .. => some r
  | _ => none

def mark (j : Judgment) : Mark := (index j,erase j)

theorem injective : Function.Injective mark := by
  intro j k h
  cases j <;> cases k <;>
    simp only [mark,index,erase,Prod.mk.injEq,reduceCtorEq] at h
  all_goals try contradiction
  all_goals
    rcases h with ⟨h,i⟩
    try cases Option.some.inj h
    simp only [Goal.javascript.injEq,Goal.prog.injEq,Goal.expr.injEq,Goal.stat.injEq,Goal.spec.injEq,← erase_eq] at i
    first | rcases i with ⟨rfl,rfl⟩; rfl | rcases i with ⟨rfl,rfl,rfl,rfl⟩; rfl

/-- Independent outputs. One projection checks the concrete raw
clause, the other constructs a typed rule with all of its premises. -/
def Rebuilt (cfg : Input) (b : Bool) (g : Mark) (xs : List Mark) : Prop :=
  ∃ j kids, Typed.Applies cfg j kids ∧ Link (model cfg) b (erase j) (kids.map erase) ∧
    mark j = g ∧ kids.map mark = xs

section
variable {cfg : Input} {b extra check : Bool} {g : Mark} {xs : List Mark}

theorem rebuild {j kids} (r : Typed.Applies cfg j kids ∧
    Link (model cfg) b (erase j) (kids.map erase))
    (e : (mark j,kids.map mark) = (g,xs)) : Rebuilt cfg b g xs :=
  ⟨_,_,r.1,r.2,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

theorem Rebuilt.raw (r : Rebuilt cfg b g xs) :
    Link (model cfg) b g.2 (xs.map Prod.snd) := by
  obtain ⟨j,kids,_,step,rfl,rfl⟩ := r
  have e : (kids.map mark).map Prod.snd = kids.map erase := List.map_map
  exact e.symm ▸ step

end

variable {cfg : Input}

structure Index (cfg : Input) where
  use : Bool → Mark → List Mark → Prop
  restores : ∀ {b g xs}, use b g xs → Rebuilt cfg b g xs

/-- Record restoration evidence alongside each application of a raw
rule. `extra = false` excludes every supplemental clause. -/
inductive Tree (db : Index cfg) (extra check : Bool) : Mark → Prop where
  | infer : db.use b g xs → (b = true → extra = true) →
    (check = true → allowed cfg g.2 = true) →
    (∀ x ∈ xs, Tree db extra check x) → Tree db extra check g

variable {db : Index cfg} {extra check : Bool} {g : Mark}

theorem Tree.raw (h : Tree db extra check g) : Target cfg extra check g.2 := by
  induction h with
  | infer step permit good _ ih =>
    refine .infer (db.restores step).raw permit good ?_
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ih a ha

theorem Tree.typed (h : Tree db extra check g) :
    ∃ j, mark j = g ∧ Typed.Derives cfg j := by
  induction h with
  | infer step _ _ _ ih =>
    obtain ⟨j,ys,apply,_,rfl,rfl⟩ := db.restores step
    refine ⟨_,rfl,.infer apply ?_⟩
    intro x hx
    obtain ⟨z,hz,d⟩ := ih (mark x) (List.mem_map_of_mem hx)
    rw [← injective hz]
    exact d

theorem Tree.checked (h : Tree db extra true g) :
    ∃ j, mark j = g ∧ Typed.Checked cfg j := by
  induction h with
  | infer step _ good _ ih =>
    obtain ⟨j,ys,apply,_,rfl,rfl⟩ := db.restores step
    refine ⟨_,rfl,.infer (typed_defined (good rfl)) apply ?_⟩
    intro x hx
    obtain ⟨z,hz,d⟩ := ih (mark x) (List.mem_map_of_mem hx)
    rw [← injective hz]
    exact d

/-- Enough to justify restoration by a local invariant on raw goals.
The caller supplies only annotations and local representation facts,
with no premise about a typed derivation or typed child tree. -/
def Closed (db : Index cfg) (extra check : Bool) (P : Mark → Prop) : Prop :=
  ∀ {g : Mark} {b ys}, P g → Link (model cfg) b g.2 ys →
    (b = true → extra = true) → (check = true → allowed cfg g.2 = true) →
    (∀ y ∈ ys, Target cfg extra check y) →
    ∃ xs, xs.map Prod.snd = ys ∧ db.use b g xs ∧ (∀ x ∈ xs, P x)

theorem Closed.tree {P : Mark → Prop} (h : Closed db extra check P)
    (d : Target cfg extra check g.2) (entry : P g) : Tree db extra check g := by
  suffices lift : ∀ q, Target cfg extra check q → ∀ i, P (i,q) → Tree db extra check (i,q) from
    lift _ d g.1 entry
  intro q u
  induction u with
  | infer step permit good kids ih =>
    intro i hi
    obtain ⟨ys,rfl,r,sub⟩ := h hi step permit good kids
    exact .infer r permit good
      (fun x hx => ih x.2 (List.mem_map_of_mem hx) x.1 (sub x hx))

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.injective
#print axioms JsProof.JSCert.Restore.rebuild
#print axioms JsProof.JSCert.Restore.Rebuilt.raw
#print axioms JsProof.JSCert.Restore.Tree.raw
#print axioms JsProof.JSCert.Restore.Tree.typed
#print axioms JsProof.JSCert.Restore.Tree.checked
#print axioms JsProof.JSCert.Restore.Closed.tree
