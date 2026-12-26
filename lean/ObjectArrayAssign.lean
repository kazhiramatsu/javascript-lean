import ObjectArrayWrite

/-! A direct array target for Object.assign under the data-only
receiver restriction. No prototype setters are assumed. A non-Number
length write requiring coercion is outside this model. The embedding
realm supplies fresh RangeError values. Other internal methods, including
getter calls and source Proxy hooks, remain parameters. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign Values

abbrev RangeFactory (S : Type) := Heap S → Value × Heap S

variable {S : Type}

def store (h : Heap S) (id : ObjectId) (r : Bool × Object) : Outcome S Bool :=
  (.normal r.1,h.setNode id r.2)

def writeLength (range : RangeFactory S) (h : Heap S) (id : ObjectId) (o : Object)
    (n : Nat) (w : Bool) (v : Value) : Option (Outcome S Bool) :=
  if !w then some (.normal false,h) else
  match v with
  | .primitive (.number x) =>
    match asLength x with
    | none =>
      let (err,next) := range h
      some (.throwValue err,next)
    | some m => some (store h id (resize o n m))
  | _ => none

def write (range : RangeFactory S) (h : Heap S) (id : ObjectId) (k : Key)
    (v : Value) : Option (Outcome S Bool) :=
  match h.node id with
  | none => none
  | some o =>
    if o.prototype.isSome then none else
    match lengthOf o with
    | none => none
    | some (n,w) =>
      if k = lengthKey then writeLength range h id o n w v
      else match o.own k with
        | some (.accessor ..) => none
        | _ => some (store h id (writeElement o n w k v))

def methods (base : Ops S) (array : Heap S → ObjectId → Bool) (range : RangeFactory S) :
    Ops S :=
  {base with
    write := fun h i k v => if array h i then write range h i k v else base.write h i k v}

variable {range : RangeFactory S} {h h₁ h₂ h₃ : Heap S} {id j : ObjectId}
  {o after : Object} {n m : Nat} {w : Bool} {k : Key} {x : Number} {v err : Value}
  {base : Ops S} {array : Heap S → ObjectId → Bool} {d : Option Descriptor}

theorem store_keeps (h : Heap S) (ne : j ≠ id) (r : Bool × Object) :
    (store h id r).2.node j = h.node j ∧ (store h id r).2.extra = h.extra :=
  ⟨Heap.node_setNode_other h ne _,rfl⟩

theorem store_result (node : h.node id = some o) (r : Bool × Object) :
    (store h id r).2.node id = some r.2 := Heap.node_setNode node _

theorem write_length_key (range : RangeFactory S) (v : Value) (node : h.node id = some o)
    (direct : o.prototype = none) (size : lengthOf o = some (n,w)) :
    write range h id lengthKey v = writeLength range h id o n w v := by
  rw [write,node]
  dsimp only
  rw [direct,size]
  rfl

theorem read_only_length (range : RangeFactory S) (v : Value) (node : h.node id = some o)
    (direct : o.prototype = none) (size : lengthOf o = some (n,false)) :
    write range h id lengthKey v = some (.normal false,h) := by
  rw [write_length_key range v node direct size]
  rfl

theorem invalid_length (node : h.node id = some o) (direct : o.prototype = none)
    (size : lengthOf o = some (n,true)) (bad : asLength x = none)
    (fresh : range h = (err,h₁)) :
    write range h id lengthKey (.primitive (.number x)) = some (.throwValue err,h₁) := by
  rw [write_length_key range _ node direct size,writeLength,bad,fresh]
  rfl

theorem valid_length (range : RangeFactory S) (node : h.node id = some o)
    (direct : o.prototype = none) (size : lengthOf o = some (n,true)) (num : asLength x = some m) :
    write range h id lengthKey (.primitive (.number x)) = some (store h id (resize o n m)) := by
  rw [write_length_key range _ node direct size,writeLength,num]
  rfl

theorem indexed_write (range : RangeFactory S) (v : Value) (node : h.node id = some o)
    (direct : o.prototype = none) (size : lengthOf o = some (n,w)) (other : k ≠ lengthKey)
    (data : ∀ g s e c, o.own k ≠ some (.accessor g s e c)) :
    write range h id k v = some (store h id (writeElement o n w k v)) := by
  rw [write,node]
  dsimp only
  rw [direct,size]
  dsimp only
  rw [ite_eq_right other]
  cases found : o.own k with
  | none => rfl
  | some desc =>
    cases desc with
    | data => rfl
    | accessor g s e c => exact False.elim (data g s e c found)

theorem assign_blocked (found : base.own h j lengthKey = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (read : base.read h₁ j lengthKey = some (.normal (.primitive (.number x)),h₂))
    (mark : array h₂ id = true) (node : h₂.node id = some o) (direct : o.prototype = none)
    (size : lengthOf o = some (n,true)) (num : asLength x = some m)
    (stop : resize o n m = (false,after)) (range : RangeFactory S) :
    (copyKey id j lengthKey).run (methods base array range) h =
      some ⟨.typeError,h₂.setNode id after,[.own j lengthKey (.normal d),
        .read j lengthKey (.normal (.primitive (.number x))),
        .write id lengthKey (.primitive (.number x)) (.normal false)]⟩ := by
  have result := valid_length range node direct size num
  rw [stop] at result
  exact key_write (ops := methods base array range) (result := .normal false)
    found visible read (by rw [methods]; dsimp only; rw [ite_eq_left mark]; exact result)

theorem assign_invalid (found : base.own h j lengthKey = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (read : base.read h₁ j lengthKey = some (.normal (.primitive (.number x)),h₂))
    (mark : array h₂ id = true) (node : h₂.node id = some o) (direct : o.prototype = none)
    (size : lengthOf o = some (n,true)) (bad : asLength x = none) (fresh : range h₂ = (err,h₃)) :
    (copyKey id j lengthKey).run (methods base array range) h =
      some ⟨.throwValue err,h₃,[.own j lengthKey (.normal d),
        .read j lengthKey (.normal (.primitive (.number x))),
        .write id lengthKey (.primitive (.number x)) (.throwValue err)]⟩ := by
  exact key_write (ops := methods base array range) (result := .throwValue err)
    found visible read (by
      rw [methods]; dsimp only; rw [ite_eq_left mark]
      exact invalid_length node direct size bad fresh)

end JsProof.Objects.Arrays
