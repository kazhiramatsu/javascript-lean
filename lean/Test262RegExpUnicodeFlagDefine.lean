import Test262RegExpUnicodeFlagSlot

/-! Bind a new literal, then define an ordinary own data property
with a fresh descriptor. Omitted descriptor fields use their standard
default values. The literal registry survives the property update. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeFlag
open Objects
open Values (Datum)
open RegExpClosures (Frame Base localVar top write read_back Created)
open RegExpFlags (Flag)
open RegExpMatch (resolve Resolved resolved fields)
open RegExpAttributes (method hooks)
open PrimitiveHome (key)

def bind (x : Frame) (name : String) (p : RegExpSyntax.Literal) : Option Frame := do
  let _ ← localVar x.heap name
  let (v,y) ← RegExpClosures.create x (.regexp p)
  return {y with heap := write y.heap name v}

def Bound (x : Frame) (name : String) (p : RegExpSyntax.Literal) (z : Frame) :=
  ∃ prev v y, localVar x.heap name = some prev ∧ Created x (.regexp p) v y ∧
    z = {y with heap := write y.heap name v} ∧ localVar z.heap name = some v

theorem bound (ok : bind x name p = some y) : Bound x name p y := by
  rw [bind] at ok
  obtain ⟨prev,old,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,z⟩,made,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,v,z,old,RegExpClosures.created made,rfl,read_back _ _ _⟩

inductive Initial where
  | writable (on : Bool)
  | value (d : Datum)
  deriving Lean.ToExpr

def Initial.fields : Initial → RegExpMatch.Fields
  | .writable on => [(key "writable",.datum (.flag on))]
  | .value d => [(key "value",.datum d)]

def define (x : Frame) (name : String) (f : Flag) (d : Initial) : Option Frame := do
  if resolve x.heap method then
    let i ← Base.id top x.heap (.named name)
    let (j,t) ← fields x.heap d.fields
    let (.normal (.object k),h) ← Properties.defineProperty .object (hooks x)
      t 3 (.object i) f.key (.object j) | none
    if k = i then some {x with heap := h} else none
  else none

def Defined (x : Frame) (name : String) (f : Flag) (d : Initial) (y : Frame) :=
  Resolved x.heap method ∧ ∃ i j t, Base.id top x.heap (.named name) = some i ∧
    fields x.heap d.fields = some (j,t) ∧ x.heap.node j = none ∧
    Properties.defineProperty .object (hooks x) t 3 (.object i) f.key (.object j) =
      some (.normal (.object i),y.heap) ∧ y = {x with heap := y.heap}

theorem defined (ok : define x name f d = some y) : Defined x name f d y := by
  unfold define at ok
  split at ok
  next ready =>
    obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,t⟩,desc,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨val,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    cases val with
    | throwValue | typeError => cases rest
    | normal v =>
      cases v with
      | primitive | symbol => cases rest
      | object k =>
        dsimp only at rest
        split at rest
        next eq =>
          subst k;cases rest
          obtain ⟨_,_,_,_,fresh,_,_⟩ := RegExpMatch.object_created desc
          exact ⟨resolved ready,i,j,t,ref,desc,fresh,ran,rfl⟩
        next => cases rest
  next => cases ok

end JsProof.Test262.RegExpUnicodeFlag
