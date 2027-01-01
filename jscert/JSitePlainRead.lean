import JSitePlainHeap
import JSiteArguments

/-! Positive query guards expose only values already present in a
    symbol-free argument sequence, environment, receiver or object. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem matched {k : String} {xs : List T} {a b : T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some (flag (a == b)))
    (h : op {} k xs = yes) (p : Free a) : Free b := by
  have e := (T.beq_iff _ _).mp (((Arguments.accepts r eq).mp h).2)
  rw [← e]
  exact p

theorem fromArgs (x y : Arguments.Values) (h : holds (F.arguments_from_2 x y))
    (p : Free x.val) : Free y.val := by
  obtain ⟨_,ok,g⟩ := (Arguments.from_iff x y).mp h
  rw [Arguments.layout y ok]
  apply node
  apply FreeList.each
  intro v mem
  obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp mem
  rw [Arguments.agreement.mpr g i v eq]
  exact p.parts.get _ (by trivial)

theorem splitArgs (x : Arguments.Values) (y : Arguments.Partition)
    (h : holds (F.arguments_first_and_rest_2 x y)) (p : Free x.val) : Free y.val := by
  obtain ⟨_,_,eq⟩ := (Arguments.rest_iff x y).mp h
  rw [eq]
  have s := p.parts
  cases eqv : x.val.args <;> rw [eqv,FreeList] at s
  · exact Free.both (by trivial) (by trivial)
  · exact Free.both s.1 (node s.2)

theorem nthArg {a : Ty} (n : E .t_int) (x : E (.seq a)) (y : E a)
    (h : holds (F.ZNth_3 n x y)) (p : Free x.val) : Free y.val := by
  obtain ⟨i,eq⟩ := Stored.typed n.property
    (Site.first (Site.inputs "ZNth" [n.val,x.val,y.val] (Site.positive h)))
  have got := (((Arguments.accepts (k:="ZNth") (xs:=[n.val,x.val,y.val])
    (b:=decide (i ≥ 0) && x.val.args[i.toNat]? == some y.val) r73 (by rw [eq]; rfl)).mp h).2)
  have eqv := (Bool.and_eq_true _ _ |>.mp got).2
  cases e : x.val.args[i.toNat]? with
  | none => rw [e] at eqv; cases eqv
  | some t =>
    rw [e] at eqv
    have same := (T.beq_iff _ _).mp eqv
    rw [← same]
    exact p.parts.item (List.mem_of_getElem? e)

theorem fromEnv (s : State) (l : E .t_env_loc) (e : E .t_env_record)
    (h : holds (F.env_record_binds_3 s l e)) (p : Free s.val) : Free e.val :=
  matched (xs:=[s.val,l.val,e.val]) (k:="env_record_binds")
    (a:=getKey (s.val.atN 1) l.val) r179 rfl h ((p.part 1).read _ (by trivial))

theorem fromDecl (d : E .t_decl_env_record) (x : E .t_string)
    (m : E .t_mutability) (v : E .t_value)
    (h : holds (F.decl_env_record_binds_4 d x m v)) (p : Free d.val) :
    Free m.val ∧ Free v.val := by
  have hp := matched (xs:=[d.val,x.val,m.val,v.val]) (k:="decl_env_record_binds")
    (a:=getKey d.val x.val) (b:=pair m.val v.val) r155 rfl h (p.read _ (by trivial))
  exact ⟨hp.part 0,hp.part 1⟩

theorem refValue (r : E .t_ref) (v : E .t_value)
    (h : holds (F.ref_is_value_2 r v)) (p : Free r.val) : Free v.val :=
  (matched (xs:=[r.val,v.val]) (k:="ref_is_value") (a:=r.val.atN 0)
    (b:=.node "ref_base_type_value" [v.val]) r462 rfl h (p.part 0)).part 0

theorem refEnvironment (r : E .t_ref) (l : E .t_env_loc)
    (h : holds (F.ref_is_env_record_2 r l)) (p : Free r.val) : Free l.val :=
  (matched (xs:=[r.val,l.val]) (k:="ref_is_env_record") (a:=r.val.atN 0)
    (b:=.node "ref_base_type_env_loc" [l.val]) r459 rfl h (p.part 0)).part 0

theorem objectBound (s : State) (l : E .t_object_loc) (o : E .t_object)
    (h : holds (F.object_binds_3 s l o)) (p : Free s.val) : Free o.val :=
  matched (xs:=[s.val,l.val,o.val]) (k:="object_binds") (a:=getObj s.val l.val)
    r324 rfl h (p.getObj _)

theorem objectMethod {a : Ty} (m : E (.slot a)) (s : State) (l : E .t_object_loc) (o : E a)
    (h : holds (F.object_method_4 m s l o)) (p : Free s.val) : Free o.val :=
  matched (xs:=[m.val,s.val,l.val,o.val]) (k:="object_method")
    (a:=slot (getObj s.val l.val) m.val.tag) r349 rfl h ((p.getObj _).slot _)

theorem objectProto (s : State) (l : E .t_object_loc) (v : E .t_value)
    (h : holds (F.object_proto_3 s l v)) (p : Free s.val) : Free v.val :=
  matched (xs:=[s.val,l.val,v.val]) (k:="object_proto")
    (a:=slot (getObj s.val l.val) "object_proto_") r357 rfl h ((p.getObj _).slot _)

theorem objectValue (s : State) (l : E .t_object_loc) (v : E .t_value)
    (h : holds (F.object_prim_value_3 s l v)) (p : Free s.val) : Free v.val :=
  (matched (xs:=[s.val,l.val,v.val]) (k:="object_prim_value")
    (a:=slot (getObj s.val l.val) "object_prim_value_") (b:=present v.val)
      r352 rfl h ((p.getObj _).slot _)).part 0

end JsProof.JSCert.Typed.NoSymbols
