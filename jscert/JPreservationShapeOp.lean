import JPreservationShapeWrapper
import JPreservationShapeSig
import JPreservationStorageApply

/-!
The only recursive fields of the invariant needed by the result
constructors are the source of res_value and both operands of UpdateEmpty.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {a b c : Ty} {x y : T} {xs : List T}

theorem record (kind v label : T) :
    Valid .t_res (.node "res" [kind,asVal v,label]) :=
  fun _ => ⟨kind,asVal v,label,rfl,idempotent v⟩

theorem result_value (r : Valid .t_res x) :
    Valid .t_resvalue (op {} "res_value" [x]) := by
  apply construct
  intro ok
  obtain ⟨kind,v,label,eq,fixed⟩ := r (by simpa using ok)
  rw [compute_eq (v := x.atN 1) r477 ok rfl,eq]
  exact fun _ => fixed

theorem update_empty (saved : Valid .t_resvalue x) (prior : Valid .t_res y) :
    Valid .t_res (op {} "res_overwrite_value_if_empty" [x,y]) := by
  apply construct
  intro ok
  have clean := both ok
  obtain ⟨kind,v,label,eq,fixed⟩ := prior clean.2
  rw [compute_eq (v := if y.atN 1 == emptyRV then y.replaceAt 1 x else y) r473 ok rfl]
  split
  · rw [eq]
    exact fun _ => ⟨kind,x,label,rfl,saved clean.1⟩
  · exact prior

theorem one (args : AllValid [a] xs) : ∃ x, xs = [x] ∧ Valid a x := by
  cases args with
  | cons h rest => cases rest; exact ⟨_,rfl,h⟩

theorem two (args : AllValid [a,b] xs) :
    ∃ x y, xs = [x,y] ∧ Valid a x ∧ Valid b y := by
  cases args with
  | cons h rest =>
    obtain ⟨y,rfl,hy⟩ := one rest
    exact ⟨_,y,rfl,h,hy⟩

theorem three (args : AllValid [a,b,c] xs) : ∃ x y z, xs = [x,y,z] := by
  cases args with
  | cons _ rest =>
    obtain ⟨y,z,rfl,_⟩ := two rest
    exact ⟨_,y,z,rfl⟩

theorem preserve {k ts t} (opKind : Produces k ts t) (live : needed t = true)
    (args : AllValid ts xs) : Valid t (op {} k xs) := by
  cases opKind with
  | storage h => exact materialized h args
  | snoc =>
    obtain ⟨_,_,rfl,left,right⟩ := two args
    exact list_snoc left right
  | cons =>
    obtain ⟨_,_,rfl,left,right⟩ := two args
    exact list_cons left right
  | concat =>
    obtain ⟨_,_,rfl,left,right⟩ := two args
    exact list_append live left right
  | append =>
    obtain ⟨_,_,rfl,left,right⟩ := two args
    exact lib_append live left right
  | make =>
    obtain ⟨_,_,rfl,left,right⟩ := two args
    exact paired left right
  | none => cases args; exact empty _
  | some =>
    obtain ⟨_,rfl,h⟩ := one args
    exact boxed h
  | nil => cases args; exact list_nil _
  | fallback =>
    obtain ⟨_,_,rfl,d,opt⟩ := two args
    exact fallback d opt
  | overwrite =>
    obtain ⟨_,_,rfl,value,prior⟩ := two args
    exact update_empty value prior
  | extract =>
    obtain ⟨_,rfl,prior⟩ := one args
    exact result_value prior
  | missing =>
    cases args
    rw [node_eq (k := "resvalue_empty") (xs := []) r482 rfl]
    exact fun _ => rfl
  | empty =>
    cases args
    rw [compute_eq (k := "res_empty") (xs := []) (v := result "normal") r469 rfl rfl]
    exact record _ emptyRV _
  | record =>
    obtain ⟨kind,v,label,rfl⟩ := three args
    apply construct
    intro ok
    rw [compute_eq (v := .node "res" [kind,asVal v,label]) r470 ok rfl]
    exact record kind v label
  | stop =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := result "break" emptyRV x) r467 ok rfl]
    exact record _ emptyRV _
  | skip =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := result "continue" emptyRV x) r468 ok rfl]
    exact record _ emptyRV _
  | returned =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := result "return" x) r474 ok rfl]
    exact record _ x _
  | raised =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := result "throw" x) r475 ok rfl]
    exact record _ x _
  | normal =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := result "normal" x) r472 ok rfl]
    exact record _ x _
  | value =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := asVal x) r485 ok rfl]
    exact fun _ => idempotent x
  | ref =>
    obtain ⟨x,rfl,_⟩ := one args
    apply construct
    intro ok
    rw [compute_eq (v := asVal x) r484 ok rfl]
    exact fun _ => idempotent x

theorem apply_valid {k ts t} (sig : Signature k ts t) (args : AllValid ts xs) :
    Valid t (op {} k xs) := by
  cases e : needed t with
  | false => exact irrelevant _ _ e
  | true => exact preserve (selected sig e) e args

end JsProof.JSCert.Typed.Invariant.Shape
