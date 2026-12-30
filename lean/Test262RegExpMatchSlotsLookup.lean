import Test262RegExpMatchSlotsBinding

/-! Receiver-preserving GetV for slice. Each argument repeats both
indexed reads in order, even when the source repeats the row number. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (child Child accessed)
open Assign (indexKey)

def method (x : Input) (h : World) : Option World := do
  let (.normal (.object i),u) ← get getter h owner (key "slice") x.receiver 3 | none
  guard (decide (i = sliceId))
  return u

def Method (x : Input) (h u : World) :=
  Get getter h owner (key "slice") x.receiver 3 (.normal (.object sliceId),u)

theorem resolved (ok : method x h = some u) : Method x h u := by
  obtain ⟨⟨v,t⟩,look,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,id,done⟩ := Assign.bind_some_iff.mp more
      cases done
      have eq : i = sliceId := of_decide_eq_true (GeneratorMeta.guarded id)
      subst i
      exact get_iff.mpr look
    | _ => cases more
  | _ => cases more

def coordinate (h : World) (pairs row col : Nat) : Option Objects.Value := do
  let j ← child h pairs (indexKey row)
  let (v,_) ← StringMutation.read h j (indexKey col)
  return v

def Coordinate (h : World) (pairs row col : Nat) (v : Objects.Value) :=
  ∃ j, Child h pairs (indexKey row) j ∧
    Get getter h j (indexKey col) (.object j) 3 (.normal v,h)

theorem observed (ok : coordinate h pairs row col = some v) : Coordinate h pairs row col v := by
  obtain ⟨j,outer,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,u⟩,inner,done⟩ := Assign.bind_some_iff.mp more
  cases done
  have eq := RegExpExecReuse.preserved inner
  subst u
  exact ⟨j,accessed outer,StringMutation.read_iff.mp inner⟩


end JsProof.Test262.RegExpMatchSlots
