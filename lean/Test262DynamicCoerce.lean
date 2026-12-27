import Test262DynamicCoerceRun

/-!
Each decoded request selects a different module. The caller receives its two namespace objects from the checked live environments. Both Script modes use the same three complete source files and admit either order of promise settlement relative to each subscription.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open Modules (File)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok)

def verify (root left right : File) : Option (Program × View × View) := do
  let p ← script false root.source
  guard (decide (Modules.Parse.ascii p.firstPath = some left.name))
  guard (decide (Modules.Parse.ascii p.secondPath = some right.name))
  guard (decide (left.name ≠ right.name))
  let a ← load root.name left
  let b ← load root.name right
  guard (pair a .string p.left)
  guard (pair b .number p.right)
  return (p,a,b)

def check : List File → Bool
  | [root,left,right] => (verify root left right).isSome
  | _ => false

structure Completed (strict : Bool) (root left right : File) (p : Program) (a b : View) : Prop where
  caller : Caller strict root.source p
  strRequest : Modules.Parse.ascii p.firstPath = some left.name
  valRequest : Modules.Parse.ascii p.secondPath = some right.name
  distinct : left.name ≠ right.name
  strGraph : Loaded root.name left a
  valGraph : Loaded root.name right b
  strObservations : Observed a .string p.left
  valObservations : Observed b .number p.right
  done : ∀ l r, ∃ u, client p a b l r = some u ∧ Finished p l r u

theorem verified {root left right p a b} (ok : verify root left right = some (p,a,b))
    (strict : Bool) : Completed strict root left right p a b := by
  unfold verify at ok
  obtain ⟨_,parse,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,src1,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,src2,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,different,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,graph1,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,graph2,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,other,ok⟩ := bind_some_iff.mp ok
  cases ok
  have str := checked (guard_ok first)
  have val := checked (guard_ok other)
  exact ⟨both parse strict,of_decide_eq_true (guard_ok src1),of_decide_eq_true (guard_ok src2),
    of_decide_eq_true (guard_ok different),loaded graph1,loaded graph2,str,val,finishClient str val⟩

def Pass (strict : Bool) (files : List File) :=
  ∃ root left right p a b, files = [root,left,right] ∧ Completed strict root left right p a b

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | [_,_] | _::_::_::_::_ => cases ok
  | [root,left,right] =>
    rw [check] at ok
    cases cert : verify root left right with
    | none => rw [cert] at ok; cases ok
    | some answer =>
      obtain ⟨p,a,b⟩ := answer
      exact ⟨root,left,right,p,a,b,rfl,verified cert strict⟩

theorem Completed.fallbacks {strict root left right p a b}
    (h : Completed strict root left right p a b) :
    a.live.read "valueOf" = some (.value ModuleLive.undef) ∧
    b.live.read "toString" = some (.value ModuleLive.undef) ∧
    cast a .number = some (p.left.alternate,trace .number false) ∧
    cast b .string = some (p.right.alternate,trace .string false) := by
  obtain ⟨_,_,absentVal,_⟩ := h.strObservations.live h.strGraph
  obtain ⟨_,_,absentStr,_⟩ := h.valObservations.live h.valGraph
  exact ⟨absentVal,absentStr,h.strObservations.secondary,h.valObservations.secondary⟩

end JsProof.Test262.DynamicCoerce
