import Test262DirectiveCall
import ObjectDefineOwn

/-!
A word can be a property key even if it cannot be a variable name.
Identity 0 denotes the target, 1 its prototype and 2 the inherited
hasOwnProperty method. Fresh accessor identities start at 3.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)

abbrev V := Objects.Value
def literal (s : Text) : V := .primitive (.text s)
def ownName := key "hasOwnProperty"
def receiver := Objects.Value.object 0

inductive Form where
  | fields | bracket | dot | accessor
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.pair : Form → Bool
  | .accessor => true
  | _ => false

inductive Closure where
  | read (name : Text)
  | write (name : Text)

structure Layout where
  target : Object := {prototype := some 1}
  next : Nat := 3
  resolve : Nat → Option Closure := fun _ => none

def setter (i : Nat) := Descriptor.accessor none (some i) true true

def pair (i : Nat) := Descriptor.accessor (some (i+1)) (some i) true true

def resolve (l : Layout) (x : Text) (i : Nat) :=
  if i = l.next then some (.write x)
  else if i = l.next + 1 then some (.read x) else l.resolve i

def extend (l : Layout) (form : Form) (x : Text) : Layout :=
  if form.pair then
    let mid := l.target.put (.string x) (setter l.next)
    {target := mid.put (.string x) (pair l.next)
     next := l.next+2
     resolve := resolve l x}
  else {l with target := l.target.put (.string x) (.fresh (literal x))}

def Slot (l : Layout) (form : Form) (x : Text) : Prop :=
  if form.pair then
    ∃ i, i+1 < l.next ∧ l.target.own (.string x) = some (pair i) ∧
      l.resolve i = some (.write x) ∧ l.resolve (i+1) = some (.read x)
  else l.target.own (.string x) = some (.fresh (literal x))

def Ordinary (l : Layout) :=
  l.target.extensible = true ∧ l.target.prototype = some 1 ∧
    l.target.own ownName = none ∧ 3 ≤ l.next

theorem frame {k : Key} (l : Layout) (form : Form) (x : Text) (ne : k ≠ .string x) :
    (extend l form x).target.own k = l.target.own k := by
  rw [extend]
  cases form.pair with
  | false => exact Object.own_put_other _ ne _
  | true => exact (Object.own_put_other _ ne _).trans (Object.own_put_other _ ne _)

theorem keeps {l : Layout} (ok : Ordinary l) (form : Form) {x : Text} (safe : ownName ≠ .string x) :
    Ordinary (extend l form x) := by
  refine ⟨?_,?_,(frame _ _ _ safe).trans ok.2.2.1,?_⟩
  · rw [extend];cases form.pair <;> exact ok.1
  · rw [extend];cases form.pair <;> exact ok.2.1
  · rw [extend]
    cases form.pair with
    | false => exact ok.2.2.2
    | true => exact Nat.le_trans ok.2.2.2 (Nat.le_add_right _ _)

theorem installed (l : Layout) (form : Form) (x : Text) : Slot (extend l form x) form x := by
  rw [Slot,extend]
  cases form.pair with
  | false => exact Object.own_put ..
  | true =>
    refine ⟨l.next,Nat.lt_succ_self _,Object.own_put ..,?_,?_⟩
    · change resolve l x l.next = _
      rw [resolve,ite_eq_left rfl]
    · change resolve l x (l.next + 1) = _
      rw [resolve,ite_eq_right (Nat.succ_ne_self _),ite_eq_left rfl]

theorem previous {l : Layout} {form : Form} {y : Text} (old : Slot l form y) (x : Text) :
    Slot (extend l form x) form y := by
  by_cases eq : y = x
  · rw [eq];exact installed ..
  have keep := frame (k := .string y) l form x (fun h => eq (Key.string.inj h))
  rw [Slot] at old ⊢
  rw [keep]
  cases kind : form.pair with
  | false => rw [kind] at old;exact old
  | true =>
    rw [kind] at old
    obtain ⟨i,bound,hit,set,get⟩ := old
    have less := Nat.lt_trans (Nat.lt_succ_self i) bound
    rw [extend,kind]
    refine ⟨i,Nat.lt_trans bound (Nat.lt_succ_of_lt (Nat.lt_succ_self _)),hit,?_,?_⟩
    · change resolve l x i = _
      rw [resolve,ite_eq_right (Nat.ne_of_lt less),ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt less))]
      exact set
    · change resolve l x (i+1) = _
      rw [resolve,ite_eq_right (Nat.ne_of_lt bound),ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt bound))]
      exact get

end JsProof.Test262.IdentifierProps
