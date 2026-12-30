import Test262IdentifierPropsLayout

/-!
Object-initializer fields, bracket and dot assignment to fresh keys,
and separate setter and getter definitions. No key may shadow the
inherited hasOwnProperty function or activate __proto__.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)
open JsProof.Objects.Properties (Fields Applied)

def setFields (i : Nat) : Fields :=
  {setter := some (some i),enumerable := some true,configurable := some true}

def getFields (i : Nat) : Fields :=
  {getter := some (some (i+1)),enumerable := some true,configurable := some true}

theorem paired {o : Object} {k : Key} (ext : o.extensible = true)
    (miss : o.own k = none) (i : Nat) :
    Applied o k (setFields i) (o.put k (setter i)) ∧
    Applied (o.put k (setter i)) k (getFields i) ((o.put k (setter i)).put k (pair i)) := by
  constructor
  · exact Properties.define_iff.mp ((Properties.create_iff miss).mpr ⟨rfl,ext,rfl⟩)
  · have own := o.own_put k (setter i)
    refine Properties.define_iff.mp ((Properties.update_iff own).mpr ⟨rfl,.inl rfl,?_⟩)
    change Properties.install _ k (pair i) = _
    rw [Properties.install,own,ite_eq_right]
    intro wrong;cases wrong

def proto : Object :=
  {properties := [(ownName,.data (.object 2) true false true)]}

def heap (o : Object) (m : S) : Heap S := ⟨[o,proto],m⟩

def Absent (o : Object) (x : Text) :=
  o.own (.string x) = none ∧ ownName ≠ .string x

theorem assignment {o : Object} {x : Text} (call : Calls S) (m : S)
    (link : o.prototype = some 1) (ext : o.extensible = true) (miss : Absent o x) :
    Objects.Set call (heap o m) 0 (.string x) (literal x) receiver 2
      (.normal true,heap (o.put (.string x) (.fresh (literal x))) m) := by
  have gone : proto.own (.string x) = none := by
    change (if Key.string x = ownName then some _ else none) = _
    rw [ite_eq_right (Ne.symm miss.2)]
  exact ⟨none,.parent (o:=o) rfl miss.1 link (.missing (o:=proto) rfl gone rfl),
    .absent (.create (o:=o) rfl miss.1 ext)⟩

def Put (l : Layout) (f : Form) (x : Text) :=
  let o := l.target
  let k := Key.string x
  let t := (extend l f x).target
  match f with
  | .fields => Applied o k (.full (.fresh (literal x))) t
  | .accessor =>
    Applied o k (setFields l.next) (o.put k (setter l.next)) ∧
    Applied (o.put k (setter l.next)) k (getFields l.next) t
  | .bracket | .dot => ∀ {S : Type} (call : Calls S) (m : S),
      Objects.Set call (heap o m) 0 k (literal x) receiver 2 (.normal true,heap t m)

theorem put {l : Layout} (base : Ordinary l) {x : Text} (miss : Absent l.target x)
    (f : Form) : Put l f x := by
  cases f with
  | fields =>
    exact Properties.define_iff.mp ((Properties.create_iff miss.1).mpr
      ⟨Properties.full_valid _,base.1,rfl⟩)
  | accessor => exact paired base.1 miss.1 l.next
  | dot | bracket => exact fun call m => assignment call m base.2.1 base.1 miss

def Distinct : List Text → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ ownName ≠ .string x ∧ Distinct xs

def Fresh (l : Layout) (xs : List Text) := ∀ x ∈ xs, l.target.own (.string x) = none
def Defined (l : Layout) (f : Form) (xs : List Text) := ∀ x ∈ xs, Slot l f x

inductive Built (f : Form) : Layout → List Text → Layout → Prop where
  | done : Built f l [] l
  | next : Put l f x → Built f (extend l f x) xs u → Built f l (x::xs) u

def build (f : Form) : Layout → List Text → Layout
  | l,[] => l
  | l,x::xs => build f (extend l f x) xs

theorem old {l : Layout} {f : Form} {x : Text} (slot : Slot l f x) (xs : List Text) :
    Slot (build f l xs) f x := by
  induction xs generalizing l with
  | nil => exact slot
  | cons y ys ih => exact ih (previous slot y)

theorem build_ok (f : Form) {xs : List Text} {l : Layout}
    (base : Ordinary l) (openSlots : Fresh l xs) (distinct : Distinct xs) :
    Built f l xs (build f l xs) ∧ Ordinary (build f l xs) ∧ Defined (build f l xs) f xs := by
  induction xs generalizing l with
  | nil => exact ⟨.done,base,fun x m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨later,safe,distinct⟩ := distinct
    have fresh : Fresh (extend l f x) xs := by
      intro y mem
      have ne : Key.string y ≠ .string x := by
        intro same
        cases Key.string.inj same
        exact later mem
      exact (frame l f x ne).trans (openSlots y (.tail _ mem))
    obtain ⟨ran,good,done⟩ := ih (keeps base f safe) fresh distinct
    refine ⟨.next (put base ⟨openSlots x (.head _),safe⟩ f) ran,good,?_⟩
    intro y mem
    cases mem with
    | head => exact old (installed _ _ _) _
    | tail _ h => exact done y h

end JsProof.Test262.IdentifierProps
