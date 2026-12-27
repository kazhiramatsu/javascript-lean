import Test262AsyncGeneratorBrandBudget

/-!
Each registered promise reaction is identified by its purpose and source index. Equal receiver arguments or identical expected constructors do not identify two call sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
def collectors (i : Nat) (cs : List Call) :=
  (elements i cs).map tag ++ [.pass,.done]

def stages (i : Nat) (cs : List Call) (all : List Call) :=
  (tests i cs).map tag ++ collectors 0 all

theorem outside_collectors (i : Nat) (cs : List Call) (k : Nat) (t : Target) :
    Site.inspect k t ∉ collectors i cs := by
  induction cs generalizing i with
  | nil => intro mem; cases mem with | tail _ m => cases m with | tail _ h => cases h
  | cons c cs ih =>
    intro mem
    change _ ∈ Site.collect i :: collectors (i+1) cs at mem
    cases mem with
    | tail _ h => exact ih _ h

theorem later_element (i : Nat) (cs : List Call) (k : Nat) (h : k < i) :
    Site.collect k ∉ collectors i cs := by
  induction cs generalizing i with
  | nil => intro mem; cases mem with | tail _ m => cases m with | tail _ f => cases f
  | cons c cs ih =>
    intro mem
    change _ ∈ Site.collect i :: collectors (i+1) cs at mem
    cases mem with
    | head => exact Nat.lt_irrefl _ h
    | tail _ m => exact ih _ (Nat.lt_succ_of_lt h) m

theorem later_probe (i : Nat) (cs all : List Call) (k : Nat) (t : Target) (h : k < i) :
    Site.inspect k t ∉ stages i cs all := by
  induction cs generalizing i with
  | nil => exact outside_collectors 0 all k t
  | cons c cs ih =>
    intro mem
    change _ ∈ Site.inspect i c.expected :: stages (i+1) cs all at mem
    cases mem with
    | head => exact Nat.lt_irrefl _ h
    | tail _ m => exact ih _ (Nat.lt_succ_of_lt h) m

theorem collectors_distinct (i : Nat) (cs : List Call) : (collectors i cs).Nodup := by
  induction cs generalizing i with
  | nil => change [Site.pass,.done].Nodup; decide
  | cons c cs ih =>
    exact List.nodup_cons.mpr ⟨later_element (i+1) cs i (Nat.lt_succ_self _),ih _⟩

theorem stage_distinct (i : Nat) (cs all : List Call) : (stages i cs all).Nodup := by
  induction cs generalizing i with
  | nil => exact collectors_distinct 0 all
  | cons c cs ih =>
    exact List.nodup_cons.mpr
      ⟨later_probe (i+1) cs all i c.expected (Nat.lt_succ_self _),ih _⟩

theorem Program.distinct (p : Program) : p.sites.Nodup := stage_distinct 0 p.calls p.calls

theorem site_distinct {xs ys : List Site} (perm : List.Perm xs ys) :
    ys.Nodup → xs.Nodup := by
  induction perm with
  | nil => exact id
  | cons x h ih =>
    intro ok
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    exact List.nodup_cons.mpr ⟨fun seen => fresh (h.mem_iff.mp seen),ih tail⟩
  | trans _ _ first last => exact fun ok => first (last ok)
  | swap x y rest =>
    intro ok
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp ok
    obtain ⟨hy,short⟩ := List.nodup_cons.mp tail
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => hx (.tail _ h),short⟩⟩
    intro present
    cases present with
    | head => exact hx (.head _)
    | tail _ inTail => exact hy inTail


theorem Completed.once {p : Program} {js : List Job} {t : World} (h : Completed p js t) :
    (js.map tag).Nodup := site_distinct h.visited p.distinct

end JsProof.Test262.AsyncGeneratorBrand
