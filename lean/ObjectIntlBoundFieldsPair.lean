import ObjectIntlBound

/-!
The two initialized receivers have independent caches in every starting
heap. Creating and reading the second preserves the first capture. All
four accesses are independent of legacy fallback behavior.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BoundFields
open Bound (Service State Fallback create remember getter created remembered first reused)

def Access (s : Service) (fn i f : ObjectId) (h t : State) :=
  ∀ (legacy : Bool) (fallback : Fallback),
    getter s fn legacy fallback (.object i) h = (.normal (.object f),t)

structure Pair (s : Service) (proto fn : ObjectId) (start : State) : Prop where
  cache :
    let (i,a) := create s proto start
    let (f,b) := remember s fn i a
    let (j,c) := create s proto b
    let (g,d) := remember s fn j c
    Access s fn i f a b ∧ Access s fn i f b b ∧ Access s fn j g c d ∧
    i ≠ j ∧ f ≠ g ∧ d.extra.captures f = some (s,i) ∧ d.extra.captures g = some (s,j) ∧
    Access s fn i f d d ∧ Access s fn j g d d

private theorem recorded {h : State} {s : Service} {proto fn i f : ObjectId}
    {a b : State} (init : create s proto h = (i,a)) (read : remember s fn i a = (f,b)) :
    Access s fn i f a b ∧ Access s fn i f b b ∧ b.extra.instances i = some ⟨s,some f⟩ ∧
    b.extra.captures f = some (s,i) ∧ b.node i = some {prototype:=some proto} ∧
    b.node f = some {prototype:=some fn} := by
  cases init;cases read
  obtain ⟨_,node,fresh⟩ := created s proto h
  obtain ⟨_,made,saved,got,_⟩ := remembered s fn (create s proto h).1 (create s proto h).2
  exact ⟨first fresh fn,reused saved fn,saved,got,Heap.allocate_preserves node {prototype:=some fn},made⟩

theorem independent (s : Service) (proto fn : ObjectId) (start : State) : Pair s proto fn start := by
  constructor
  have firstPair := recorded (s:=s) (proto:=proto) (fn:=fn) (h:=start) rfl rfl
  let i := (create s proto start).1
  let a := (create s proto start).2
  let f := (remember s fn i a).1
  let b := (remember s fn i a).2
  let j := (create s proto b).1
  let c := (create s proto b).2
  let g := (remember s fn j c).1
  let d := (remember s fn j c).2
  have secondPair := recorded (s:=s) (proto:=proto) (fn:=fn) (h:=b) rfl rfl
  have allocated : b.node j = none := (created s proto b).1
  have untouched : c.node g = none := (remembered s fn j c).1
  have old : b.node i = some {prototype:=some proto} := firstPair.2.2.2.2.1
  have oldFn : c.node f = some {prototype:=some fn} :=
    Heap.allocate_preserves firstPair.2.2.2.2.2 {prototype:=some proto}
  have distinct : i ≠ j := fun eq => by rw [eq,allocated] at old;cases old
  have separate : f ≠ g := fun eq => by rw [eq,untouched] at oldFn;cases oldFn
  have saved : d.extra.instances i = some ⟨s,some f⟩ :=
    ((remembered s fn j c).2.2.2.2.1 _ distinct).trans
      ((Bound.other distinct b.extra.instances ⟨s,none⟩).trans firstPair.2.2.1)
  have captured : d.extra.captures f = some (s,i) :=
    ((remembered s fn j c).2.2.2.2.2 _ separate).trans firstPair.2.2.2.1
  exact ⟨firstPair.1,firstPair.2.1,secondPair.1,distinct,separate,captured,secondPair.2.2.2.1,
    reused saved fn,secondPair.2.1⟩

end JsProof.Objects.Intl.BoundFields
