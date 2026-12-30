import Test262SmTargetMethodsCalls

/-!
A nonempty finite sequence of calls with exact binary64 guards. Construction allocates a different receiver on every visit and once more before the final member loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

def Repeat (n : Nat) (P : Prop) := Rounds n (fun _ (_ _ : Unit) => P) 0 n () ()

theorem repeat_iff {n : Nat} {P} (positive : 0 < n) (bound : n ≤ 2^53) :
    Repeat n P ↔ P := by
  constructor
  · intro ran
    obtain ⟨_,_,_,once⟩ := Rounds.last ran positive
    exact once
  · intro yes
    obtain ⟨t,ran,ok⟩ := SmTargetCall.execute (valid:=fun _ : Unit => True)
      (effect:=fun _ (_ _ : Unit) => P) bound (fun _ _ _ _ => ⟨(),yes,trivial⟩) n
      (Nat.zero_add _) (s:=()) trivial
    exact ran

def Group.ok (g : Group) :=
  decide ([num g.argument] = [num g.body.methodValue]) &&
  decide ([num g.assigned] = [num g.body.setterValue])

structure Cycles (n : Nat) (strict : Bool) (h : Store) (recv f depth : Nat) (g : Group) : Prop where
  methods : Repeat n (MethodCall h recv f depth strict g)
  reads : Repeat n (GetterCall h recv f depth strict g)
  writes : Repeat n (SetterCall h recv f depth strict g)

theorem cycles_iff {h recv owner f depth n e strict g}
    (positive : 0 < n) (bound : n ≤ 2^53) (route : Route h recv owner f depth g.body e) :
    Group.ok g = true ↔ Cycles n strict h recv f depth g := by
  rw [Group.ok,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(repeat_iff positive bound).mpr ⟨route.called _,enter_iff.mpr a⟩,
      (repeat_iff positive bound).mpr (getter route),(repeat_iff positive bound).mpr (setter route b)⟩
  · intro ok
    exact ⟨enter_iff.mp ((repeat_iff positive bound).mp ok.methods).called,
      enter_iff.mp ((repeat_iff positive bound).mp ok.writes).called⟩

structure Construct (_i : Nat) (h t : Store) : Prop where
  created : FunctionNew.Base.Constructed deny FunctionNew.noop 0 5 1 h
    (.normal (.object h.nodes.length),t)
  observed : ∀ outer, getNewTarget (some (CallTarget.enter 5 5 [] (some h.nodes.length))::outer) =
    some (.object 5)
  result : t = (h.allocate cell).2

theorem Construct.receiver {i h t} (c : Construct i h t) :
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some cell ∧
    t.nodes.length = h.nodes.length + 1 := by
  rw [c.result]
  refine ⟨h.allocate_fresh cell,h.node_allocate cell,?_⟩
  change (h.nodes ++ [cell]).length = _
  rw [List.length_append]
  rfl

theorem construct {p h} (ok : Active p h) (i : Nat) :
    Construct i h (h.allocate cell).2 := by
  have make := FunctionNew.Base.Constructed.entered (body:=FunctionNew.noop) (fallback:=0)
    (out:=(.normal .undef,(h.allocate cell).2)) ok.read rfl (by rfl)
  exact ⟨make,fun _ => rfl,rfl⟩

structure Allocation (p : Program) (h t : Store) (recv : Nat) : Prop where
  loops : ∃ u, Rounds p.count Construct 0 p.count h u ∧ Construct p.count u t ∧
    recv = u.nodes.length
  active : Active p t
  receiver : t.node recv = some cell

theorem allocate {p h} (ok : Active p h) (bound : p.count ≤ 2^53) :
    ∃ t i, Allocation p h t i := by
  obtain ⟨u,ran,live⟩ := SmTargetCall.execute (effect:=Construct) bound
    (fun i _ _ active => ⟨_,construct active i,active.kept cell⟩) p.count (Nat.zero_add _) ok
  exact ⟨_,_,⟨⟨u,ran,construct live p.count,rfl⟩,live.kept cell,u.node_allocate cell⟩⟩

theorem Allocation.count {p h t i} (ok : Allocation p h t i) :
    i = h.nodes.length + p.count ∧ t.nodes.length = i+1 := by
  obtain ⟨u,ran,last,rfl⟩ := ok.loops
  have cnt := ran.linear (fun s => s.nodes.length) 1 (fun _ _ _ hit => hit.receiver.2.2)
  rw [Nat.mul_one] at cnt
  exact ⟨cnt,last.receiver.2.2⟩

end JsProof.Test262.SmTargetMethods
