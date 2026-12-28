import ObjectGlobalBinding

/-!
Top-level const declarations for a fresh Script. Instantiate all names
before the first initializer. Running an initializer removes its own
temporal dead zone and leaves the remaining bindings uninitialized.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.TopLevel.Constants

inductive Declared (strict : Bool) : List Key → Env → Env → Prop where
  | nil : Declared strict [] e e
  | cons : e.declare (.script strict) k .constant = some t →
      Declared strict ks t z → Declared strict (k::ks) e z

def Pending (e : Env) (ks : List Key) :=
  ∀ k, k ∈ ks → find k e.locals = some Kind.constant.initial

variable {strict : Bool} {ks : List Key} {k : Key} {e t : Env}

theorem prepare (strict : Bool) (distinct : ks.Nodup)
    (vacant : ∀ x, x ∈ ks → find x e.locals = none) :
    ∃ z, Declared strict ks e z ∧ z.target = e.target ∧ Pending z ks ∧
      ∀ q, q ∉ ks → find q z.locals = find q e.locals := by
  induction ks generalizing e with
  | nil =>
    exact ⟨e,.nil,rfl,fun _ m => (by cases m),fun _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    let t := e.push k Kind.constant.initial
    have step : e.declare (.script strict) k .constant = some t := by
      unfold Env.declare
      rw [vacant k (.head ks)]
      rfl
    have free : ∀ x, x ∈ ks → find x t.locals = none := by
      intro x mem
      have ne : k ≠ x := fun eq => fresh (eq.symm ▸ mem)
      exact (find_other _ ne _).trans (vacant x (.tail k mem))
    obtain ⟨z,rest,global,pending,keeps⟩ := ih tail free
    refine ⟨z,.cons step rest,global,?_,?_⟩
    · intro x mem
      cases mem with
      | head => exact (keeps _ fresh).trans (find_head ..)
      | tail _ h => exact pending x h
    · intro q outside
      have ne : k ≠ q := fun eq => outside (eq ▸ List.Mem.head _)
      exact (keeps q (fun m => outside (.tail _ m))).trans (find_other _ ne _)

structure Initialized (strict : Bool) (e : Env) (k : Key) (v : Value) (t : Env) : Prop where
  tdz : e.read (.script strict) k = none
  init : e.initialize k v = some t
  result : t.read (.script strict) k = some v
  immutable : ∀ w, t.assign (.script strict) k w = none
  global : t.target = e.target
  frame : ∀ q, k ≠ q → t.read (.script strict) q = e.read (.script strict) q

theorem start (strict : Bool) (v : Value) (distinct : (k::ks).Nodup)
    (pending : Pending e (k::ks)) :
    ∃ t, Initialized strict e k v t ∧ Pending t ks := by
  have slot := pending k (.head ks)
  refine ⟨e.push k ⟨some v,false⟩,
    ⟨?_,?_,read_head e (.script strict) k ⟨some v,false⟩,fun w => TopLevel.immutable e k _ v w,rfl,fun q ne => read_other _ _ ne _⟩,?_⟩
  · unfold Env.read
    rw [slot]
    rfl
  · rw [Env.initialize,slot]
    rfl
  · intro q m
    have ne : k ≠ q := fun eq => (List.nodup_cons.mp distinct).1 (eq.symm ▸ m)
    exact (find_other _ ne _).trans (pending q (.tail k m))

end JsProof.Objects.TopLevel.Constants
