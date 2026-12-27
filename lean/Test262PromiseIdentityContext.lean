import Test262PromiseIdentitySelect

/-!
Successive assignments use the ordinary heap, carrying the previous state forward. The entire sequence leaves the ledger and read trace unchanged. Its last right-hand side survives in an own data descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Heap ctorKey target)

def current : Option Primitive → Heap
  | none => initial true
  | some v => setField true ctorKey v.value

def latest (last : Option Primitive) : List Trial → Option Primitive
  | [] => last
  | a :: xs => latest (some a.assign) xs

def trial (h : Heap) (a : Trial) : Option Heap := do
  let t ← replace h ctorKey a.assign.value
  let ⟨u,.typeError,none⟩ ← resolve t a.context.value | none
  return u

def contexts (h : Heap) : List Trial → Option Heap
  | [] => some h
  | a :: xs => do contexts (← trial h a) xs

theorem one (last : Option Primitive) (a : Trial) :
    trial (current last) a = some (current (some a.assign)) := by
  have assigned : replace (current last) ctorKey a.assign.value = some (current (some a.assign)) := by
    cases last with
    | none => exact (write_ctor true _).2
    | some v => exact overwrite _ _
  unfold trial
  rw [assigned]
  change (resolve (current (some a.assign)) a.context.value).bind _ = _
  rw [primitive_first]
  rfl

theorem all_contexts (last : Option Primitive) (xs : List Trial) :
    contexts (current last) xs = some (current (latest last xs)) := by
  induction xs generalizing last with
  | nil => rfl
  | cons a xs ih =>
    rw [contexts,one]
    exact ih _

theorem latest_nonempty (last : Option Primitive) (a : Trial) (xs : List Trial) :
    ∃ p, latest last (a :: xs) = some p ∧ p = (xs.foldl (fun _ x => x.assign) a.assign) := by
  induction xs generalizing last a with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons b xs ih => exact ih (some a.assign) b

theorem final_context (a : Trial) (xs : List Trial) :
    ∃ t node, contexts (initial true) (a :: xs) = some t ∧ t.node target = some node ∧
      node.own ctorKey = some (.fresh ((xs.foldl (fun _ x => x.assign) a.assign).value)) ∧
      t.extra = (initial true).extra := by
  obtain ⟨p,last,eq⟩ := latest_nonempty none a xs
  have complete := all_contexts none (a :: xs)
  rw [last,eq] at complete
  exact ⟨_,_,complete,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseIdentity
