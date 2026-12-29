import Test262ModuleShadowRead

/-!
A single exported numeric binding, a missing binding or a rejected
module load. Keep the shadow namespace and its errors in the inner
realm. Only a primitive value can cross this boundary unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleShadow
open Values ModuleLive

def leaf (name x : String) (n : Nat) : UnitSource :=
  ⟨name,[.declaration x (.variable (some (.literal (.number (.ofNat n))))),.publish x x]⟩

def table (name x : String) (n : Nat) := database [leaf name x n]

inductive Projection where
  | numeric (v : Number)
  | missing
  | raised (msg : Text)
  | syntax
  deriving Repr, DecidableEq

-- HasOwnProperty on a module namespace consults [[GetOwnProperty]].
-- Check Get independently, including the value it obtains from the
-- current binding. An abrupt access is outside this fragment.
def project (db : Modules.Table) (t : Env) (name key : String) : Option Projection :=
  match ModuleNamespace.own db t name (.name key) with
  | some (.ok none) => some .missing
  | some (.ok (some d)) =>
    match ModuleNamespace.read db t name (.name key) with
    | some (.ok (.scalar (.number v))) =>
      if d = ModuleNamespace.exported (.scalar (.number v)) then some (.numeric v) else none
    | _ => none
  | _ => none

inductive Projected (db : Modules.Table) (t : Env) (name key : String) : Projection → Prop where
  | missing : ModuleNamespace.own db t name (.name key) = some (.ok none) →
      Projected db t name key .missing
  | numeric (v) : ModuleNamespace.own db t name (.name key) =
        some (.ok (some (ModuleNamespace.exported (.scalar (.number v))))) →
      ModuleNamespace.read db t name (.name key) = some (.ok (.scalar (.number v))) →
      Projected db t name key (.numeric v)

theorem projected {db t name key r} (ok : project db t name key = some r) :
    Projected db t name key r := by
  unfold project at ok
  split at ok
  · cases ok
    exact .missing (by assumption)
  · split at ok
    · split at ok
      · subst_vars
        cases ok
        exact .numeric _ (by assumption) (by assumption)
      · contradiction
    · contradiction
  · contradiction

def exported (name key x : String) (n : Nat) : Option Projection := do
  let u := leaf name x n
  let db := table name x n
  guard (Modules.admissible (record u.code) && decide (Modules.link db name = some .ready) &&
    decide (ModuleNamespace.has db name (.name "then") = some false))
  let s ← instantiate db [u]
  let t ← run db s [u]
  project db t name key

structure Loaded (name key x : String) (n : Nat) (s t : Env) (r : Projection) : Prop where
  valid : Modules.admissible (record (leaf name x n).code) = true
  link : Modules.Links (table name x n) name .ready
  noThen : ModuleNamespace.has (table name x n) name (.name "then") = some false
  created : instantiate (table name x n) [leaf name x n] = some s
  executed : Runs (table name x n) s [leaf name x n] t
  delivered : Projected (table name x n) t name key r

theorem loaded {name key x n r} (ok : exported name key x n = some r) :
    ∃ s t, Loaded name key x n s t r := by
  unfold exported at ok
  obtain ⟨_,h,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨s,a,last⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨t,b,c⟩ := Objects.Assign.bind_some_iff.mp last
  simp only [guard, Bool.and_eq_true,decide_eq_true_eq] at h
  split at h
  next k => exact ⟨s,t,k.1.1,Modules.link_sound k.1.2,k.2,a,runs b,projected c⟩
  · contradiction

end JsProof.Test262.ModuleShadow
