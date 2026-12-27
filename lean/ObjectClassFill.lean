import ObjectClassSchedule

/-!
A public field initializer runs before defining its own data property.
The initialized prefix is retained on a user exception. A rejected
static definition produces a TypeError rather than a user exception.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

open Compound (Flow chain_iff)
variable {S A : Type}

inductive Filled (start : Start S A) (id : ObjectId) :
    Heap S → List (Pending A) → Heap S → Prop where
  | nil : Filled start id h [] h
  | cons {p : Pending A} :
    start h id p.init = some (.normal v,t) → Defined t id p.name (.fresh v) u →
    Filled start id u ps w → Filled start id h (p::ps) w

inductive Interrupted (start : Start S A) (id : ObjectId) (err : Value) :
    Heap S → List (Pending A) → Heap S → Prop where
  | here {p : Pending A} :
    start h id p.init = some (.throwValue err,t) → Interrupted start id err h (p::ps) t
  | later {p : Pending A} :
    start h id p.init = some (.normal v,t) → Defined t id p.name (.fresh v) u →
    Interrupted start id err u ps w → Interrupted start id err h (p::ps) w

variable {start : Start S A} {id : ObjectId} {err v : Value} {h t u w : Heap S}
  {p : Pending A} {ps : List (Pending A)} {k : Key}

theorem write_normal {r : Value} (ok : writeField h id k v = some (.normal r,t)) :
    r = .object id ∧ Defined h id k (.fresh v) t := by
  have applied : Properties.Applies .object h id k (.full (.fresh v)) (.normal r,t) :=
    Properties.applyOne_iff.mp ok
  have eq : r = .object id := by cases applied;rfl
  cases eq
  exact ⟨rfl,applied⟩

theorem no_user_throw (bad : writeField h id k v = some (.throwValue err,t)) : False := by
  have applied : Properties.Applies .object h id k (.full (.fresh v)) (.throwValue err,t) :=
    Properties.applyOne_iff.mp bad
  cases applied

theorem fill_cons {out : Outcome S Unit} :
    fill start id h (p::ps) = some out ↔
      Flow (start h id p.init) (fun value t =>
        Flow (writeField t id p.name value) fun _ u result =>
          fill start id u ps = some result) out := by
  rw [fill]
  exact chain_iff fun _ _ _ => chain_iff fun _ _ _ => Iff.rfl

theorem filled_iff :
    fill start id h ps = some (.normal (),w) ↔ Filled start id h ps w := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok;exact .nil
    | cons p ps ih =>
      cases fill_cons.mp ok with
      | normal first rest =>
        cases rest with
        | normal written final => exact .cons first (write_normal written).2 (ih final)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first written _ ih =>
      exact fill_cons.mpr (.normal first (.normal (install_iff.mpr written) ih))

theorem interrupted_iff :
    fill start id h ps = some (.throwValue err,w) ↔ Interrupted start id err h ps w := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok
    | cons p ps ih =>
      cases fill_cons.mp ok with
      | thrown first => exact .here first
      | normal first rest =>
        cases rest with
        | thrown never => exact False.elim (no_user_throw never)
        | normal written final => exact .later first (write_normal written).2 (ih final)
  · intro ok
    induction ok with
    | here failed => exact initializer_exception failed
    | later first written _ ih =>
      exact fill_cons.mpr (.normal first (.normal (install_iff.mpr written) ih))

theorem Interrupted.prefix (ok : Interrupted start id err h ps w) :
    ∃ before p after t, ps = before ++ p::after ∧ Filled start id h before t ∧
      start t id p.init = some (.throwValue err,w) := by
  induction ok with
  | here failed => exact ⟨[],_,_,_,rfl,.nil,failed⟩
  | later first written _ ih =>
    obtain ⟨_,_,_,_,rfl,ran,bad⟩ := ih
    exact ⟨_::_,_,_,_,rfl,.cons first written ran,bad⟩

theorem skip_tail (before : Filled start id h ps t) (fails : start t id p.init = some (.throwValue err,w))
    (others : List (Pending A)) :
    fill start id h (ps ++ p::others) = some (.throwValue err,w) := by
  apply interrupted_iff.mpr
  induction before with
  | nil => exact .here fails
  | cons first write _ ih => exact .later first write (ih fails)

end JsProof.Objects.ClassDefinition
