import FlowTemporalChainCollect

/-!
Connect the snapshot, own descriptor, Get and array allocations
to the unfused Object.entries event sequence. Determinism of enumeration
fixes the entire heap even though it leaves Temporal metadata open.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (dense firstKey lastKey table Entries via)
open Enumerate (two_entries twoEvents)

theorem enumeration (node : w.heap.node i = some (table r id extra)) :
    Entries r w i id extra (output r id extra w) ∧ w.extendsHeap (output r id extra w) := by
  let x := w.heap.nodes.length
  let u := w.push (pair r firstKey id) none
  have first : TemporalChain.Duo r u x "year2000" id :=
    w.heap.node_allocate (pair r firstKey id)
  have wu := w.push_preserves (pair r firstKey id) none
  cases extra with
  | none =>
    have ut := u.push_preserves (dense r [.object x]) none
    exact ⟨.only (x:=x) (j:=u.heap.nodes.length)
      (fun call => TemporalChain.single (u:=u) call node rfl rfl)
      (u.heap.node_allocate _) (TemporalChain.ArrayAt.keep first ut),World.append wu ut⟩
  | some h =>
    let y := u.heap.nodes.length
    let m := u.push (pair r lastKey h) none
    have second : TemporalChain.Duo r m y "year1" h := u.heap.node_allocate (pair r lastKey h)
    have um := u.push_preserves (pair r lastKey h) none
    have mt := m.push_preserves (dense r [.object x,.object y]) none
    have ut := World.append um mt
    refine ⟨.both (x:=x) (y:=y) (j:=m.heap.nodes.length) ?_
      (m.heap.node_allocate _) (TemporalChain.ArrayAt.keep first ut)
      (TemporalChain.ArrayAt.keep second mt),World.append wu ut⟩
    exact fun call => two_entries (x:=firstKey) (y:=lastKey)
      (u:=u.heap) (t:=m.heap) call node (by rfl) (by rfl) (by rfl) rfl rfl rfl

theorem same_heap (one : Entries r w i id extra t) (two : Entries r w i id extra u) :
    t.heap = u.heap := by
  let call : Objects.Calls S := fun _ _ _ h => (.typeError,h)
  cases one with
  | only left _ _ =>
    cases two with
    | only right _ _ => exact congrArg Enumerate.Trace.heap ((left call).deterministic (right call))
  | both left _ _ _ =>
    cases two with
    | both right _ _ _ => exact congrArg Enumerate.Trace.heap ((left call).deterministic (right call))

theorem transport (ok : Entries r w i id extra t) (eq : u.heap = t.heap) :
    Entries r w i id extra u := by
  cases t with | mk h intern sym =>
    cases u with | mk g slots supply =>
      change g = h at eq
      subst g
      cases ok with
      | only events arr duo => exact .only events arr duo
      | both events arr one two => exact .both events arr one two

theorem entries_iff (node : w.heap.node i = some (table r id extra)) :
    Pass (entries r i id extra false) w a t b ↔ Entries r w i id extra t ∧ b = a := by
  rw [collected node,ite_eq_right Bool.false_ne_true]
  have valid := (enumeration node).1
  exact and_congr ⟨fun eq => transport valid eq,fun ok => same_heap ok valid⟩ Iff.rfl

end JsProof.Test262.TemporalChainComposition
