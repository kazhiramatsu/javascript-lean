import Test262ModuleNamespaceWorld

/-!
ECMA-262 §§7.3.15–16. Integrity checks and repeated freezing attempts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

-- The namespace is already non-extensible. Its only possible symbol
-- property, @@toStringTag, is already non-writable and non-configurable.
-- For each string name the current descriptor must be obtained before
-- the compatible-property test. In particular this can throw in a TDZ.
def freezeKeys (db : Modules.Table) (env : Env) (m : String) :
    List Key → Option (Outcome V)
  | [] => yes (.space m)
  | key::rest =>
    chain (own db env m key) fun current =>
      match current with
      | none => freezeKeys db env m rest
      | some _ =>
        let c : Change := {configurable := some false, writable := some false}
        chain (defineProperty db env m key c) fun ok =>
          if ok then freezeKeys db env m rest else abrupt .typeError

def freeze (db : Modules.Table) (env : Env) (m : String) : Option (Outcome V) :=
  if preventExtensions m then
    chain (keys db env m .all) (freezeKeys db env m)
  else abrupt .typeError

def frozenKeys (db : Modules.Table) (env : Env) (m : String) :
    List Key → Option (Outcome Bool)
  | [] => yes true
  | key::rest =>
    chain (own db env m key) fun current =>
      if current.any (fun d => d.configurable || d.writable) then yes false
      else frozenKeys db env m rest

def isFrozen (db : Modules.Table) (env : Env) (m : String) : Option (Outcome Bool) :=
  if extensible m then yes false
  else chain (keys db env m .all) (frozenKeys db env m)

theorem freeze_empty {db m} (h : names db m = some []) (env : Env) :
    freeze db env m = yes (.space m) ∧ isFrozen db env m = yes true := by
  rw [freeze,isFrozen,(own_keys h env).2]
  exact ⟨rfl,rfl⟩

theorem freeze_export {db env m x rest value}
    (h : names db m = some (x::rest))
    (d : own db env m (.name x) = yes (some (exported value))) :
    freeze db env m = abrupt .typeError ∧ isFrozen db env m = yes false := by
  rw [freeze,isFrozen,(own_keys h env).2]
  let ks := rest.map Key.name ++ [Key.tag]
  change freezeKeys db env m (.name x::ks) = _ ∧ frozenKeys db env m (.name x::ks) = _
  rw [freezeKeys,frozenKeys]
  unfold defineProperty
  rw [d]
  exact ⟨rfl,rfl⟩

theorem freeze_tdz {db env m x rest}
    (h : names db m = some (x::rest))
    (d : own db env m (.name x) = abrupt .reference) :
    freeze db env m = abrupt .reference ∧ isFrozen db env m = abrupt .reference := by
  rw [freeze,isFrozen,(own_keys h env).2]
  let ks := rest.map Key.name ++ [Key.tag]
  change freezeKeys db env m (.name x::ks) = _ ∧ frozenKeys db env m (.name x::ks) = _
  rw [freezeKeys,frozenKeys,d]
  exact ⟨rfl,rfl⟩

-- No admitted internal definition modifies a namespace. A successful
-- definition merely certifies compatibility. Each new attempt therefore
-- starts from the very same module environment.
def attempt (db : Modules.Table) (env : Env) (m : String) (e : Runtime.Error) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let .error actual ← freeze db env m | none
    guard (actual == e)
    return (← attempt db env m e n) + 1

theorem repeat_failure {db env m e} (h : freeze db env m = abrupt e) (n : Nat) :
    attempt db env m e n = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [attempt,h]
    change (guard ((e == e) = true) >>= fun _ : _root_.Unit =>
        attempt db env m e n >>= fun k => some (k + 1)) = _
    rw [beq_self_eq_true]
    change (attempt db env m e n >>= fun k => some (k + 1)) = _
    rw [ih]
    rfl

theorem retry_frozen_export {db env m x rest value}
    (h : names db m = some (x::rest))
    (d : own db env m (.name x) = yes (some (exported value))) (n : Nat) :
    attempt db env m .typeError n = some n ∧ isFrozen db env m = yes false :=
  ⟨repeat_failure (freeze_export h d).1 n,(freeze_export h d).2⟩

end JsProof.Test262.ModuleNamespace
