import ObjectCompound

/-!
Simple assignment, ECMA-262 (2025) §13.15.2. Construct a reference,
evaluate the right-hand side, then perform PutValue. No GetValue of
the left-hand side occurs. The value returned is the RHS value even
if a non-strict write quietly fails.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Assignment
open Values

open Compound (Flow chain chain_iff)

structure Actions (S R : Type) where
  resolve : Heap S → Option (Outcome S R)
  identifier : R → Option Text := fun _ => none
  anonymous : Bool := false
  rhs : Heap S → Option Text → Option (Outcome S Value)
  write : Heap S → R → Value → Option (Outcome S Unit)

variable {S R : Type} (a : Actions S R)

def name (r : R) := if a.anonymous then a.identifier r else none

def run (h : Heap S) : Option (Outcome S Value) :=
  chain (a.resolve h) fun ref t =>
    chain (a.rhs t (name a ref)) fun v u =>
      chain (a.write u ref v) fun _ w => some (.normal v,w)

def Executes (h : Heap S) : Outcome S Value → Prop :=
  Flow (a.resolve h) fun ref t =>
    Flow (a.rhs t (name a ref)) fun v u =>
      Flow (a.write u ref v) fun _ w out => (.normal v,w) = out

variable {a} {h t u w : Heap S} {out other : Outcome S Value} {r : R} {v e : Value}

theorem run_iff : run a h = some out ↔ Executes a h out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ =>
    chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff

theorem Executes.unique (p : Executes a h out) (q : Executes a h other) : out = other :=
  Option.some.inj ((run_iff.mpr p).symm.trans (run_iff.mpr q))

theorem normal_iff : Executes a h (.normal v,w) ↔
    ∃ ref t u, a.resolve h = some (.normal ref,t) ∧ a.rhs t (name a ref) = some (.normal v,u) ∧
      a.write u ref v = some (.normal (),w) := by
  constructor
  · intro ran
    cases ran with
    | normal lhs next =>
      cases next with
      | normal rhs store =>
        cases store with
        | normal set result =>
          cases result
          exact ⟨_,_,_,lhs,rhs,set⟩
  · rintro ⟨_,_,_,lhs,rhs,set⟩
    exact .normal lhs (.normal rhs (.normal set rfl))

theorem rhs_first (lhs : a.resolve h = some (.normal r,t))
    (rhs : a.rhs t (name a r) = some (.throwValue e,u)) :
    run a h = some (.throwValue e,u) := run_iff.mpr (.normal lhs (.thrown rhs))

theorem write_failed (lhs : a.resolve h = some (.normal r,t))
    (rhs : a.rhs t (name a r) = some (.normal v,u))
    (failed : a.write u r v = some (.typeError,w)) :
    run a h = some (.typeError,w) := run_iff.mpr (.normal lhs (.normal rhs (.failed failed)))

theorem write_thrown (lhs : a.resolve h = some (.normal r,t))
    (rhs : a.rhs t (name a r) = some (.normal v,u))
    (failed : a.write u r v = some (.throwValue e,w)) :
    run a h = some (.throwValue e,w) := run_iff.mpr (.normal lhs (.normal rhs (.thrown failed)))

end JsProof.Objects.Assignment
