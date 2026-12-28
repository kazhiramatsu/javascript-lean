import ObjectRegExpCaptureArray

/-! ECMA-262 (2025) §22.2.7.2 steps 30–34. The list contains one
optional name per numbered capture. Only a participating capture locks
the field against later duplicates in alternate branches. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNames
open Values (Text)
open RegExpCore (Cursor)

abbrev Names := List (Option Text)

def hasNames (ns : Names) := ns.any Option.isSome

def locked : Option Descriptor → Bool
  | some (.data (.primitive (.text _)) _ _ _) => true
  | _ => false

def write (o : Object) (key : Key) (v : Value) :=
  if locked (o.own key) then o else o.put key (.fresh v)

def append (x : Cursor) : Nat → Names → Object → Object
  | _,[],o => o
  | i,none :: ns,o => append x (i+1) ns o
  | i,some name :: ns,o => append x (i+1) ns (write o (.string name) (x.value i))

def groups (x : Cursor) (ns : Names) := append x 1 ns {}

theorem unchanged (x : Cursor) (i : Nat) (ns : Names) (o : Object) :
    (append x i ns o).prototype = o.prototype := by
  induction ns generalizing i o with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | none => exact ih _ _
    | some => rw [append,ih,write];split <;> rfl

theorem null_prototype (x : Cursor) (ns : Names) :
    (groups x ns).prototype = none := unchanged _ _ _ _

theorem remembered (x : Cursor) (i : Nat) (ns : Names) {o : Object}
    (ok : locked (o.own k) = true) :
    (append x i ns o).own k = o.own k := by
  induction ns generalizing i o with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | none => exact ih _ ok
    | some a =>
      have eq : (write o (.string a) (x.value i)).own k = o.own k := by
        rw [write]
        split
        next => rfl
        next no =>
          apply Object.own_put_other
          intro same
          rw [same] at ok
          exact no ok
      rw [append,ih _ (by rw [eq];exact ok),eq]

-- Independent projection of any queried name onto the first
-- participating slot. None denotes absence, some undef an own miss.
def choose (x : Cursor) (q : Text) : Nat → Names → Option Value
  | _,[] => none
  | i,none :: ns => choose x q (i+1) ns
  | i,some name :: ns =>
    if q = name then
      match x.slot i with
      | some s => some (.primitive (.text s))
      | none => (choose x q (i+1) ns).or (some .undef)
    else choose x q (i+1) ns

def fallback (q : Text) (o : Object) (v : Option Value) :=
  (v.map Descriptor.fresh).or (o.own (.string q))

theorem projection (x : Cursor) (q : Text) (i : Nat) (ns : Names) (o : Object)
    (free : locked (o.own (.string q)) = false) :
    (append x i ns o).own (.string q) = fallback q o (choose x q i ns) := by
  induction ns generalizing i o with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | none => exact ih _ _ free
    | some a =>
      rw [choose,append]
      split
      next same =>
        subst a
        rw [write,free,ite_eq_right Bool.false_ne_true,Cursor.value]
        cases found : x.slot i with
        | some v =>
          dsimp only
          rw [remembered _ _ _ (by rw [Object.own_put];rfl),Object.own_put]
          rfl
        | none =>
          dsimp only
          rw [ih _ _ (by rw [Object.own_put];rfl),fallback,Object.own_put]
          cases choose x q (i+1) ns <;> rfl
      next ne =>
        have eq : (write o (.string a) (x.value i)).own (.string q) = o.own (.string q) := by
          rw [write]
          split
          · rfl
          · exact Object.own_put_other _ (fun h => ne (Key.string.inj h)) _
        rw [ih _ _ (by rw [eq];exact free),fallback,eq]
        rfl

theorem property (x : Cursor) (ns : Names) (q : Text) :
    (groups x ns).own (.string q) = (choose x q 1 ns).map Descriptor.fresh := by
  rw [groups,projection _ _ _ _ _ rfl]
  cases choose x q 1 ns <;> rfl

end JsProof.Objects.RegExpNames

