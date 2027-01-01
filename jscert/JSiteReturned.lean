import JSiteConvert

/-!
A previously returned ES value is stronger evidence than a raw Value.
The request contains the earlier outcome, not the current result. Inspect
its normal payload before converting it to a Boolean. In particular a
reference, an empty normal result or an internal symbol is insufficient.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete SiteModel Invariant Objects
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s t r : T} {a : Ty} {k : String} {ts : List Ty} {xs : List T} {v : Objects.Value}

theorem requestOperands (h : Code s (.request a) (.node k xs))
    (sig : Signature k ts (.request a)) (width : ts.length = xs.length) :
    Codes s ts xs := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer a => cases a
  | node sig' route args =>
    rw [← signature_unique sig' sig .same .same route
      ((Negatives.codesWidth args).symm.trans width.symm)]
    exact args

theorem returnedOutcome (h : Code s .t_out (.node "out_ter" [t,r])) :
    Invariant.Outcome (.node "out_ter" [t,r]) := by
  cases h with
  | source h => cases h with | node invalid _ _ _ => contradiction
  | answer a => cases a
  | node _ stored args =>
    rw [← Negatives.codesWidth args] at stored
    have impossible : route "out_ter" 2 ≠ some ("out_ter",2,"node") := by
      rw [r379]
      decide
    exact False.elim (impossible stored)
  | out ok _ => exact ok

theorem normalizedValue {x : T} (h : Normal t x) (payload : asVal x = .val v) :
    Invariant.Value t (.val v) := by
  cases h with
  | empty => cases payload
  | reference ref => cases ref <;> cases payload
  | value valid =>
    obtain ⟨w,rfl⟩ := valid.raw
    change T.val w = T.val v at payload
    exact payload ▸ valid

theorem resultValue (h : Invariant.Result t r) (payload : r.atN 1 = .val v) :
    Invariant.Value t (.val v) := by
  cases h with
  | normal valid => exact normalizedValue valid payload
  | returned valid | raised valid => exact normalizedValue (.value valid) payload
  | stopped valid _ | continued valid _ =>
    rcases valid with rfl|value
    · cases payload
    · exact normalizedValue (.value value) payload

theorem outcomeValue {o : T} (h : Invariant.Outcome o)
    (payload : (o.atN 1).atN 1 = .val v) : Invariant.Value (o.atN 0) (.val v) := by
  cases h with
  | diverged => cases payload
  | terminated _ res => exact resultValue res payload

theorem previousValue (state : T) (heap : State) (x : E .t_value)
    (ok : (F.out_ter_2 heap x).val.ok = true)
    (h : Code state .t_out (F.out_ter_2 heap x).val) : Invariant.Value heap.val x.val := by
  have ready := inputs "out_ter" [heap.val,(F.res_normal_1 (F.resvalue_value_1 x)).val] ok
  have normal := inputs "res_normal" [(F.resvalue_value_1 x).val] (first (rest ready))
  have child := inputs "resvalue_value" [x.val] (first normal)
  obtain ⟨w,eq⟩ := Stored.typed x.property (first child)
  have rv : (F.resvalue_value_1 x).val = .val w :=
    compute_eq (k:="resvalue_value") r485 child (by rw [eq]; rfl)
  have resultEq : (F.res_normal_1 (F.resvalue_value_1 x)).val = result "normal" (.val w) :=
    compute_eq (k:="res_normal") r472 normal (by rw [rv]; rfl)
  have output : (F.out_ter_2 heap x).val = .node "out_ter" [heap.val,result "normal" (.val w)] :=
    compute_eq (k:="out_ter") r379 ready (by rw [resultEq]; rfl)
  rw [output] at h
  rw [eq]
  exact outcomeValue (v:=w) (returnedOutcome h) rfl

theorem descriptorBool {k : String}
    (sig : Signature k [.t_out,.t_object_loc,.t_descriptor] (.request .t_descriptor))
    (node : route k 3 = some (k,3,"node"))
    (state : State) (ctx : Typed.Context) (heap : State) (x : E .t_value)
    (obj : E .t_object_loc) (d : E .t_descriptor)
    (input : Invariant.At state.val ctx.val (.request .t_descriptor)
      (op {} k [(F.out_ter_2 heap x).val,obj.val,d.val])) :
    Fits (F.convert_value_to_boolean_1 x) := by
  have ready := inputs k _ input.cleanCode
  have shape := node_eq node ready
  have code := input.code
  rw [shape] at code
  cases requestOperands code sig rfl with
  | args head _ => exact valueBool x (previousValue state.val heap x (first ready) head)

end JsProof.JSCert.Typed.Total.Site
