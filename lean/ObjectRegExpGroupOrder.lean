import ObjectRegExpTrackExec

/-! RegExpBuiltinExec step 34. A name keeps the creation position
of its first appearance irrespective of which alternative matched.
This applies both to a later replacement of undefined and to a
duplicate skipped because a prior slot participated. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGroupPositions
open RegExpNames (Names groups append write locked)
open Values (Text)

def push (ks : List Key) (k : Key) := if k ∈ ks then ks else ks ++ [k]

def order : Names → List Key → List Key
  | [],ks => ks
  | none :: ns,ks => order ns ks
  | some name :: ns,ks => order ns (push ks (.string name))

theorem present (o : Object) (has : (o.own k).isSome = true) :
    push o.creationOrder k = o.creationOrder :=
  ite_eq_left ((o.mem_creationOrder k).mpr has)

theorem put (o : Object) (k : Key) (d : Descriptor) :
    (o.put k d).creationOrder = push o.creationOrder k := by
  rw [Object.creationOrder_put]
  split
  next has => exact (present o has).symm
  next no =>
    rw [push,ite_eq_right (fun m => no ((o.mem_creationOrder k).mp m))]

theorem text_write (o : Object) (k : Key) (v : Value) :
    (write o k v).creationOrder = push o.creationOrder k := by
  rw [write]
  split
  next yes =>
    have has : (o.own k).isSome = true := by
      cases eq : o.own k with
      | none => rw [eq] at yes;cases yes
      | some => rfl
    exact (present o has).symm
  next => exact put ..

theorem insertion (x : RegExpCore.Cursor) (ns : Names) (i : Nat) (o : Object) :
    (append x i ns o).creationOrder = order ns o.creationOrder := by
  induction ns generalizing i o with
  | nil => rfl
  | cons k ns ih =>
    cases k with
    | none => exact ih _ _
    | some name => rw [append,order,ih,text_write]

theorem text_order (x : RegExpCore.Cursor) (ns : Names) :
    (groups x ns).creationOrder = order ns [] := insertion x ns 1 {}

theorem text_keys (x y : RegExpCore.Cursor) (ns : Names) :
    (groups x ns).ownKeys = (groups y ns).ownKeys := by
  unfold Object.ownKeys
  rw [text_order,text_order]

def held : Option Descriptor → Bool
  | some (.data (.object _) _ _ _) => true
  | _ => false

def masked (g : Object) : Option Text → Option Text
  | none => none
  | some k => if held (g.own (.string k)) then none else some k

def install (g : Object) (label : Option Text) (v : Value) : Object :=
  match masked g label with
  | none => g
  | some k => g.put (.string k) (.fresh v)

theorem skipped {g : Object} (old : g.own (.string k) = some (.fresh (.object j))) :
    masked g (some k) = none ∧ install g (some k) v = g := by
  rw [install,masked,old]
  exact ⟨rfl,rfl⟩

theorem installed {g : Object} (unlocked : held (g.own (.string k)) = false) :
    masked g (some k) = some k ∧
      (install g (some k) v).own (.string k) = some (.fresh v) := by
  rw [install,masked,unlocked]
  exact ⟨rfl,Object.own_put ..⟩

theorem pair_write (g : Object) (name : Text) (v : Value) :
    (install g (some name) v).creationOrder = push g.creationOrder (.string name) := by
  rw [install,masked]
  cases yes : held (g.own (.string name)) with
  | true =>
    have has : (g.own (.string name)).isSome = true := by
      cases eq : g.own (.string name) with
      | none => rw [eq] at yes;cases yes
      | some => rfl
    exact (present g has).symm
  | false => exact put g (.string name) (.fresh v)

theorem unchanged (g : Object) (name : Option Text) (v : Value) :
    (install g name v).prototype = g.prototype := by
  rw [install];split <;> rfl

end JsProof.Objects.RegExpGroupPositions
