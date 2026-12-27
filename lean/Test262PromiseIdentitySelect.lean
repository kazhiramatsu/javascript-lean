import Test262PromiseIdentitySyntax

/-!
A primitive receiver fails before any constructor access. For a branded input, identity is tested by Get on constructor. Only a mismatch allocates a destination and retrieves then synchronously. A saved method is the payload of the delayed job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Val Heap ctorKey thenKey target proto builtin native calls read)
open Objects (Object ObjectId Key)

def source : Val := .object target
def owner : Val := .object native

def base (pending : Bool) : PromiseLift.Trial :=
  {method := .chain,base := if pending then .pending else .fulfilled .undef}

def initial (pending : Bool) : Heap := (base pending).initial

def replace (h : Heap) (k : Key) (v : Val) : Option Heap := do
  let (.normal true,t) ← Objects.set calls h target k v source 4 | none
  return t

def setField (pending : Bool) (k : Key) (v : Val) :=
  (initial pending).setNode target ((base pending).baseNode.put k (.fresh v))

theorem write_ctor (p : Bool) (v : Val) :
    Objects.Set calls (initial p) target ctorKey v source 4 (.normal true,setField p ctorKey v) ∧
    replace (initial p) ctorKey v = some (setField p ctorKey v) := by
  cases p <;> exact ⟨Objects.set_iff.mpr rfl,rfl⟩

theorem write_then (p : Bool) (v : Val) :
    Objects.Set calls (initial p) target thenKey v source 4 (.normal true,setField p thenKey v) ∧
    replace (initial p) thenKey v = some (setField p thenKey v) := by
  cases p <;> exact ⟨Objects.set_iff.mpr rfl,rfl⟩

theorem overwrite (v w : Val) :
    replace (setField true ctorKey v) ctorKey w = some (setField true ctorKey w) := rfl

def update (h : Heap) (ledger : PromiseLift.Ledger) :=
  {h with extra := {h.extra with ledger}}

def allocate (h : Heap) : ObjectId × Heap :=
  let (id,t) := h.allocate {prototype := some proto}
  (id,update t h.extra.ledger.alloc)

def defer (h : Heap) : Option Started := do
  let (id,t) := allocate h
  let (.normal (.object fn),u) ← read t target thenKey source | none
  guard (fn == builtin)
  return ⟨u,.normal (.object id),some ⟨target,h.extra.ledger.fresh,fn⟩⟩

def resolve (h : Heap) : Val → Option Started
  | .object id => do
    guard (id == native)
    let (.normal constructor,t) ← read h target ctorKey source | none
    if constructor == owner then return ⟨t,.normal source,none⟩
    defer t
  | _ => some ⟨h,.typeError,none⟩

theorem primitive_first (h : Heap) (v : Primitive) :
    resolve h v.value = some ⟨h,.typeError,none⟩ := by
  cases v <;> rfl

theorem returned (h t : Heap) (same : read h target ctorKey source = some (.normal owner,t)) :
    resolve h owner = some ⟨t,.normal source,none⟩ := by
  rw [owner,resolve,same]
  rfl

theorem unchanged (v : Val) :
    let h := setField false thenKey v
    resolve h owner = some ⟨PromiseLift.log h (.read ctorKey source),.normal source,none⟩ :=
  returned _ _ rfl

end JsProof.Test262.PromiseIdentity
