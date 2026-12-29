import Test262ModuleNamespaceKeys

/-!
GetModuleNamespace uses two slots per resolved module. Binding names,
import sites and source spelling do not determine allocation identity.
Identifiers are fresh in the namespace projection of a single realm.
The invariant is preserved at any valid starting allocation counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleIdentity

structure Address where
  owner : String
  deferred : Bool
  deriving Repr, DecidableEq

structure Pool where
  fresh : Nat
  lookup : Address → Option Nat

def empty (n : Nat) : Pool := ⟨n,fun _ => none⟩

structure Valid (p : Pool) : Prop where
  bound : ∀ {a n}, p.lookup a = some n → n < p.fresh
  unique : ∀ {a b n}, p.lookup a = some n → p.lookup b = some n → a = b

theorem initial (n) : Valid (empty n) :=
  by constructor <;> intros <;> contradiction

def Pool.install (s : Pool) (k : Address) : Pool :=
  ⟨s.fresh+1,fun x => if x = k then some s.fresh else s.lookup x⟩

def Pool.get (s : Pool) (k : Address) : Nat × Pool :=
  match s.lookup k with
  | some id => (id,s)
  | none => (s.fresh,s.install k)

def Extends (s t : Pool) :=
  ∀ {a n}, s.lookup a = some n → t.lookup a = some n

theorem allocated (s : Pool) (k : Address) :
    (s.get k).2.lookup k = some (s.get k).1 := by
  unfold Pool.get
  cases slot : s.lookup k with
  | none => simp only [Pool.install,ite_true]
  | some => exact slot

theorem retains (s : Pool) (k : Address) : Extends s (s.get k).2 := by
  intro a id hit
  unfold Pool.get
  cases slot : s.lookup k with
  | some => exact hit
  | none =>
    have ne : a ≠ k := by intro eq; rw [eq,slot] at hit; contradiction
    simp only [Pool.install,ite_eq_right ne,hit]

theorem repeated (s : Pool) (k : Address) (u : Pool) (later : Extends (s.get k).2 u) :
    u.get k = ((s.get k).1,u) := by
  rw [Pool.get,later (allocated s k)]

theorem inserted {s : Pool} (ok : Valid s) (key : Address) : Valid (s.install key) := by
  constructor
  · intro a i hit
    simp only [Pool.install] at hit ⊢
    split at hit
    · cases hit; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ok.bound hit)
  · intro a b id left right
    simp only [Pool.install] at left right
    split at left
    next e =>
      split at right
      next f => exact e.trans f.symm
      next =>
        cases left
        exact False.elim (Nat.lt_irrefl _ (ok.bound right))
    next =>
      split at right
      next =>
        cases right
        exact False.elim (Nat.lt_irrefl _ (ok.bound left))
      next => exact ok.unique left right

theorem preserved {s : Pool} (ok : Valid s) (key : Address) : Valid (s.get key).2 := by
  unfold Pool.get
  cases s.lookup key with
  | none => exact inserted ok _
  | some => exact ok

theorem same_iff {s : Pool} (ok : Valid s) (a b : Address) :
    (s.get a).1 = ((s.get a).2.get b).1 ↔ a = b := by
  have first := allocated s a
  have second := allocated (s.get a).2 b
  have earlier := retains (s.get a).2 b first
  constructor
  · intro e
    rw [e] at earlier
    exact (preserved (preserved ok a) b).unique earlier second
  · intro e
    cases e
    have eq := repeated s a (s.get a).2 (fun h => h)
    rw [eq]

theorem distinct {s : Pool} (ok : Valid s) (name) :
    (s.get ⟨name,false⟩).1 ≠ ((s.get ⟨name,false⟩).2.get ⟨name,true⟩).1 := by
  intro equal
  have impossible := (same_iff ok _ _).mp equal
  cases impossible

end JsProof.Test262.ModuleIdentity
