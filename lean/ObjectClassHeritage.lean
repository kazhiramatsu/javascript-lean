import ObjectCompound

/-!
ClassDefinitionEvaluation after GetValue of a present ClassHeritage,
ECMA-262 (2025), 15.7.14. The IsConstructor branch precedes Get. A
throwing, missing, mutating or proxy prototype read is supplied by the
embedding. Unsupported reads are distinct from TypeError.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

open Compound (chain Flow chain_iff)
variable {S : Type}

structure Parent where
  ctor : ObjectId
  proto : Option ObjectId
  deriving DecidableEq, Repr, Lean.ToExpr

structure Heritage (S : Type) where
  functionPrototype : ObjectId
  constructor : ObjectId → Bool
  read : Heap S → ObjectId → Option (Outcome S Value)

def checked (id : ObjectId) (v : Value) : Completion Parent :=
  match v with
  | .primitive .null => .normal ⟨id,none⟩
  | .object p => .normal ⟨id,some p⟩
  | _ => .typeError

def objectParent (ops : Heritage S) (h : Heap S) (id : ObjectId) :
    Option (Outcome S Parent) :=
  if ops.constructor id then
    chain (ops.read h id) fun v t => some (checked id v,t)
  else some (.typeError,h)

def select (ops : Heritage S) (h : Heap S) : Value → Option (Outcome S Parent)
  | .primitive .null => some (.normal ⟨ops.functionPrototype,none⟩,h)
  | .object id => objectParent ops h id
  | _ => some (.typeError,h)

def Selected (ops : Heritage S) (h : Heap S) : Value → Outcome S Parent → Prop
  | .primitive .null,out => (.normal ⟨ops.functionPrototype,none⟩,h) = out
  | .object id,out =>
    (ops.constructor id = false ∧ (.typeError,h) = out) ∨
    (ops.constructor id = true ∧ Flow (ops.read h id) (fun v t result => (checked id v,t) = result) out)
  | _,out => (.typeError,h) = out

variable {ops : Heritage S} {h t : Heap S} {id : ObjectId}
  {v e : Value} {parent : Parent} {out : Outcome S Parent}

theorem skipped (no : ops.constructor id = false) :
    select ops h (.object id) = some (.typeError,h) := by
  rw [select,objectParent,no];rfl

theorem select_object : select ops h (.object id) = some out ↔ Selected ops h (.object id) out := by
  rw [select,objectParent,Selected]
  cases ops.constructor id with
  | false =>
    constructor
    · intro eq;exact .inl ⟨rfl,Option.some.inj eq⟩
    · rintro (⟨_,rfl⟩|⟨bad,_⟩)
      · rfl
      · cases bad
  | true =>
    have via : chain (ops.read h id) (fun v t => some (checked id v,t)) = some out ↔
        Flow (ops.read h id) (fun v t result => (checked id v,t) = result) out :=
      chain_iff fun _ _ _ => Option.some.injEq _ _ |>.to_iff
    constructor
    · intro ok;exact .inr ⟨rfl,via.mp ok⟩
    · rintro (⟨bad,_⟩|⟨_,ok⟩)
      · cases bad
      · exact via.mpr ok

theorem select_iff : select ops h v = some out ↔ Selected ops h v out := by
  cases v with
  | object id => exact select_object
  | symbol s => exact ⟨Option.some.inj,congrArg some⟩
  | primitive x => cases x <;> exact ⟨Option.some.inj,congrArg some⟩

theorem through_get (yes : ops.constructor id = true)
    (get : ops.read h id = some (.normal v,t)) :
    select ops h (.object id) = some (checked id v,t) :=
  select_object.mpr (.inr ⟨yes,.normal get rfl⟩)

theorem getter_exception (yes : ops.constructor id = true)
    (get : ops.read h id = some (.throwValue e,t)) :
    select ops h (.object id) = some (.throwValue e,t) :=
  select_object.mpr (.inr ⟨yes,.thrown get⟩)

theorem constructor_effect (ok : select ops h (.object id) = some (.normal parent,t)) :
    ops.constructor id = true ∧
    ∃ value, ops.read h id = some (.normal value,t) ∧ checked id value = .normal parent := by
  rcases select_object.mp ok with ⟨_,bad⟩|⟨yes,flow⟩
  · cases bad
  · cases flow with
    | normal got result =>
      cases Prod.mk.inj result with
      | intro same final => cases final;exact ⟨yes,_,got,same⟩

theorem unsupported (yes : ops.constructor id = true) (get : ops.read h id = none) :
    select ops h (.object id) = none := by
  rw [select,objectParent,yes,chain,get];rfl

end JsProof.Objects.ClassDefinition
