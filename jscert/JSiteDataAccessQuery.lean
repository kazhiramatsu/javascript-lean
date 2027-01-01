import JSiteDataAccessMember

/-!
Compose any object reference target with a unique normal property read.
The evaluation contract needs the object value invariant. The raw query
and statement equivalences hold even for a malformed external value.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s m t : State} {cfg : Input} {ctx : Typed.Context} {i : Nat} {word : Text}
  {strict : Bool} {e : E .t_expr} {out : E .t_out} {l : E .t_object_loc}
  {k : E .t_string} {x : E .t_value} {v : Objects.Value}

theorem read_query (target : Local.Target cfg s ctx e.val m (raw i word strict))
    (addr : l.val = loc i) (key : k.val = units word) (hm : StateOK m.val)
    (ht : t.val.ok = true) (value : x.val = .val v)
    (only : ∀ o, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) o) ↔
      o.val = normalOut t.val (.val v)) :
    Local.Query cfg s ctx .t_value (Local.fetch e.val) (answer t.val (.val v)) := by
  let r : E .t_ref := ⟨_,target.reference.typed hm⟩
  have entered : Execution.Derives cfg (.expr s ctx e (F.out_ter_2 m r)) :=
    (target.response.iff rfl).mpr (emit_ref (r:=r) hm.clean rfl)
  have read := get (r:=r) (strict:=strict) rfl addr key ((only _).mpr (out_eq ht value))
  refine ⟨⟨_,_,node_eq r724 (single_ok target.source.clean),return_eq ht value,
    .red_spec_expr_get_value s ctx e _ _ entered (.red_spec_expr_get_value_1 s m ctx r _ read)⟩,?_⟩
  exact fun step shape => expression (e:=e) (strict:=strict) addr key hm.clean ht
    (fun _ run => target.response.force run rfl) (fun _ => (only _).mp) step shape

theorem read_evaluation (target : Local.Target cfg s ctx e.val m (raw i word strict))
    (addr : l.val = loc i) (key : k.val = units word)
    (hm : StateOK m.val) (ht : StateOK t.val) (frame : Later m.val t.val)
    (value : Value t.val (.val v))
    (only : ∀ o, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) o) ↔
      o.val = normalOut t.val (.val v)) :
    Local.Evaluation cfg s ctx e.val t (.val v) :=
  ⟨target.state,target.context,target.source,target.typed,ht,target.frame.trans frame,value,
    read_query target addr key hm ht.clean (x:=⟨_,value.typed⟩) rfl only⟩

theorem read_statement (target : Local.Target cfg s ctx e.val m (raw i word strict))
    (addr : l.val = loc i) (key : k.val = units word) (hm : StateOK m.val)
    (ht : t.val.ok = true) (value : x.val = .val v)
    (only : ∀ o, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) o) ↔
      o.val = normalOut t.val (.val v)) :
    Execution.Derives cfg (.stat s ctx (F.stat_expr_1 e) out) ↔
      out.val = normalOut t.val (.val v) := by
  constructor
  · exact fun run => statement (e:=e) (strict:=strict) addr key target.source.clean hm.clean ht
      (fun _ h => target.response.force h rfl) (fun _ => (only _).mp) run
      (node_eq r918 (single_ok target.source.clean))
  · intro final
    have eq : out = F.out_ter_2 t x := Subtype.ext (final.trans (out_eq ht value).symm)
    subst out
    have query := read_query target addr key hm ht value only
    have step : Execution.Derives cfg (.spec s ctx (F.spec_expr_get_value_1 e) (F.ret_2 t x)) :=
      (query.iff (node_eq r724 (single_ok target.source.clean))).mpr (return_eq ht value)
    exact .red_stat_expr s ctx e _ _ step (.red_stat_expr_1 s t ctx x)

end JsProof.JSCert.Typed.Invariant.PropertyRef
