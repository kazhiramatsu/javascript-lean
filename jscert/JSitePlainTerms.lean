import JSitePlainInput

/-!
Constructors and inversions used by the symbol-flow check. A fault node
has no symbols but is still not accepted as a successful projection.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {k : String} {xs : List T} {x y z : T}

theorem assembled (r : route k xs.length = some (k,xs.length,"node")) (h : FreeList xs) :
    Free (op {} k xs) := by
  by_cases ready : xs.all T.ok = true
  · rw [Invariant.node_eq r ready]; exact node h
  · simp [op,ready,Free]

theorem projected (r : route k xs.length = some (k,xs.length,"node"))
    (ok : (op {} k xs).ok = true) (h : Free (op {} k xs)) : FreeList xs := by
  rw [Invariant.node_eq r (Site.inputs k xs ok),Free] at h
  exact h

theorem produced (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some y) (h : Free y) : Free (op {} k xs) := by
  by_cases ready : xs.all T.ok = true
  · rw [Invariant.compute_eq r ready eq]; exact h
  · simp [op,ready,Free]

theorem resultOf (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some y)
    (ok : (op {} k xs).ok = true) (h : Free (op {} k xs)) : Free y := by
  rw [Invariant.compute_eq r (Site.inputs k xs ok) eq] at h
  exact h

theorem view (h : Free x) : Free (Concrete.normal x) := by
  unfold Concrete.normal
  split
  · exact h
  · exact h.result (by trivial)

theorem unview (h : Free (Concrete.normal x)) : Free x := by
  unfold Concrete.normal at h
  split at h
  · exact h
  · exact original (h.part 1)

theorem captured (r : route k 1 = some (k,1,"compute"))
    (eq : compute {} k [x] = some (asVal x))
    (ok : (op {} k [x]).ok = true) (h : Free (op {} k [x])) : FreeList [x] :=
  ⟨original (resultOf r eq ok h),trivial⟩

theorem field (r : route k 1 = some (k,1,"compute"))
    (eq : compute {} k [x] = some x)
    (ok : (op {} k [x]).ok = true) (h : Free (op {} k [x])) : FreeList [x] :=
  ⟨resultOf r eq ok h,trivial⟩

theorem uncaught (ok : (op {} "out_ter" [x,y]).ok = true)
    (h : Free (op {} "out_ter" [x,y])) : FreeList [x,y] := by
  have got : Free (.node "out_ter" [x,Concrete.normal y]) := resultOf r379 rfl ok h
  exact ⟨got.part 0,unview (got.part 1),trivial⟩

theorem unitResult (ok : (op {} "out_void" [x]).ok = true)
    (h : Free (op {} "out_void" [x])) : FreeList [x] := by
  have got : Free (.node "out_ter" [x,result "normal"]) := resultOf r380 rfl ok h
  exact ⟨got.part 0,trivial⟩

theorem resultField (r : route k 1 = some (k,1,"compute")) (kind : String)
    (eq : compute {} k [x] = some (result kind x))
    (ok : (op {} k [x]).ok = true) (h : Free (op {} k [x])) : FreeList [x] := by
  have got := resultOf r eq ok h
  exact ⟨original (got.part 1),trivial⟩

theorem saved (r : route k 2 = some (k,2,"compute"))
    (eq : compute {} k [x,y] = some (.node "specret_val" [x,y]))
    (ok : (op {} k [x,y]).ok = true) (h : Free (op {} k [x,y])) : FreeList [x,y] :=
  (resultOf r eq ok h).parts

theorem savedValue (ok : (op {} "vret" [x,y]).ok = true)
    (h : Free (op {} "vret" [x,y])) : FreeList [x,y] := by
  have got : Free (.node "specret_val" [x,asVal y]) := resultOf r1018 rfl ok h
  exact ⟨got.part 0,original (got.part 1),trivial⟩

theorem normalPayload {heap : State} {v : E .t_value}
    (ok : (F.out_ter_2 heap v).val.ok = true) (h : Free (F.out_ter_2 heap v).val) : Free v.val := by
  let r := F.resvalue_value_1 v
  have clean := Site.inputs "out_ter" [heap.val,(F.res_normal_1 r).val] ok
  have normalOk := Site.first (Site.rest clean)
  have resOk := Site.first (Site.inputs "res_normal" [r.val] normalOk)
  have n := (uncaught (x:=heap.val) (y:=(F.res_normal_1 r).val) ok h).2.1
  have result := (resultField (k:="res_normal") (x:=r.val) r472 "normal" rfl normalOk n).1
  exact (captured (k:="resvalue_value") (x:=v.val) r485 rfl resOk result).1

theorem descriptorPayload (r : route k 3 = some (k,3,"node"))
    (s : State) (v : E .t_value) (l : E .t_object_loc) (d : E .t_descriptor)
    (ok : (op {} k [(F.out_ter_2 s v).val,l.val,d.val]).ok = true)
    (h : Free (op {} k [(F.out_ter_2 s v).val,l.val,d.val])) :
    Site.Visible.Ordinary v := by
  have clean := Site.first (Site.inputs k [(F.out_ter_2 s v).val,l.val,d.val] ok)
  exact (normalPayload (heap:=s) (v:=v) clean (projected r ok h).1).symbol

theorem before_scope {j : Judgment} (h : Before j) : Site.Visible.Scope j := by
  cases j with
  | javascript | stat | prog => trivial
  | expr s c e _ =>
    intro ok v eq
    have m : Free e.val := h.2.2
    rw [eq] at m ok
    exact Free.symbol (projected (k:="spec_to_boolean") (xs:=[v.val]) r864 ok m).1
  | @spec a s c e _ =>
    intro ok _ t v l d eq
    have m : Free e.val := h.2.2
    rcases eq with eq | eq | eq <;> rw [eq] at m ok
    · exact descriptorPayload (k:="spec_to_descriptor_1c") r868 t v l d ok m
    · exact descriptorPayload (k:="spec_to_descriptor_2c") r871 t v l d ok m
    · exact descriptorPayload (k:="spec_to_descriptor_4c") r877 t v l d ok m

end JsProof.JSCert.Typed.NoSymbols
