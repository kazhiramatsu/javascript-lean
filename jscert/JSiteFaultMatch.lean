import JSiteFaultBoundary
import JSiteDispatch

/-!
Only the two accessor clauses can see a pending Boolean result here.
The previously obtained return is normal, so abort is unavailable.
The location test is inconsistent with that Boolean, independently of
all children and even of the chosen final outcome.
-/
namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Routing Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option backward.match.sparseCases false
set_option Elab.async false

def AccessorTag (k : String) : Prop := k = "expr_object_3_get" ∨ k = "expr_object_3_set"

def Bad (x : T) : Prop :=
  ∃ k a b s tail, AccessorTag k ∧
    x = .node k [a,b,.node "out_ter" [s,result "normal" yes],tail]

theorem candidatesGet : candidates "expr_object_3_get" = [6] := by decide +kernel
theorem candidatesSet : candidates "expr_object_3_set" = [6] := by decide +kernel

theorem badTag {x : T} (h : Bad x) : AccessorTag x.tag := by
  obtain ⟨_,_,_,_,_,tag,rfl⟩ := h
  exact tag

theorem badRoute {x : T} (h : Bad x) : x.tag ≠ "" ∧ candidates x.tag = [6] := by
  rcases badTag h with get|set
  · rw [get]; exact ⟨by decide,candidatesGet⟩
  · rw [set]; exact ⟨by decide,candidatesSet⟩

theorem noBypass {x : T} (h : Bad x) : ¬ Bypass x := by
  obtain ⟨k,a,b,s,t,tag,rfl⟩ := h
  let r := T.node "out_ter" [s,result "normal" yes]
  have hit : outAt (.node k [a,b,r,t]) = present r := by
    rcases tag with rfl|rfl <;> rfl
  rintro ⟨o,input,abrupt⟩
  have eq : o.val = r := (List.cons.inj (T.node.inj (input.symm.trans hit)).2).1
  change op {} "abort" [o.val] = yes at abrupt
  rw [eq] at abrupt
  have ok : [r].all T.ok = true := Site.inputs "abort" [r] (by rw [abrupt]; simp [yes,flag,T.ok])
  have answer : op {} "abort" [r] = no := compute_eq r74 ok rfl
  rw [answer] at abrupt
  cases abrupt

theorem returnedYes (s : State) (v : E .t_value) (t : T)
    (eq : (F.out_ter_2 s v).val = .node "out_ter" [t,result "normal" yes])
    (ok : (F.out_ter_2 s v).val.ok = true) : v.val = yes := by
  let rv := F.resvalue_value_1 v
  let res := F.res_normal_1 rv
  have ready := Site.inputs "out_ter" [s.val,res.val] ok
  have one := Site.inputs "res_normal" [rv.val] (Site.first (Site.rest ready))
  have payload := Site.inputs "resvalue_value" [v.val] (Site.first one)
  have vraw : rv.val = asVal v.val :=
    compute_eq (k:="resvalue_value") r485 payload rfl
  have rraw : res.val = result "normal" rv.val :=
    compute_eq (k:="res_normal") r472 one rfl
  have oraw : (F.out_ter_2 s v).val = .node "out_ter" [s.val,normal res.val] :=
    compute_eq (k:="out_ter") r379 ready rfl
  rw [oraw,rraw,vraw] at eq
  have read := congrArg (fun x => (x.atN 1).atN 1) eq
  change asVal (asVal v.val) = yes at read
  cases hv : v.val <;> rw [hv] at read <;> first | exact read | cases read

theorem fromObject {k : String} (r : route k 4 = some (k,4,"node"))
    (a b : T) (s : State) (v : E .t_value) (t : T)
    (bad : Bad (op {} k [a,b,(F.out_ter_2 s v).val,t])) : v = truthValue := by
  obtain ⟨k',a',b',s',t',_,eq⟩ := bad
  obtain ⟨_,parts,ok⟩ := (Site.node_iff r k' _).mp eq
  have reply := (List.cons.inj (List.cons.inj (List.cons.inj parts).2).2).1
  have hv := returnedYes s v s' reply (Site.first (Site.rest (Site.rest ok)))
  have gt : truthValue.val = yes := flagValue true
  exact Subtype.ext (hv.trans gt.symm)

theorem badInitial {s : State} (hs : StateOK s.val) : Bad (get s).val ∧ Bad (set s).val := by
  have clean : [base.val,prop.val,(answer s true).val,rest.val].all T.ok = true := by
    simp [base,thrower_identity,loc,T.ok,prop,CallerSite.callerKey.clean,answerOk s hs.clean,
      show rest.val.ok = true by exact (@total_nil_0 _).2]
  have getEq : (get s).val = .node "expr_object_3_get" [base.val,prop.val,(answer s true).val,rest.val] :=
    Invariant.node_eq (k:="expr_object_3_get") r265 clean
  have setEq : (set s).val = .node "expr_object_3_set" [base.val,prop.val,(answer s true).val,rest.val] :=
    Invariant.node_eq (k:="expr_object_3_set") r266 clean
  rw [getEq,setEq,answerResult s hs.clean]
  exact ⟨⟨_,_,_,s.val,_,.inl rfl,rfl⟩,⟨_,_,_,s.val,_,.inr rfl,rfl⟩⟩

end JsProof.JSCert.Typed.FaultCollision
