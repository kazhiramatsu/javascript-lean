import JSiteDataExactRead

/-!
Converse for every possible Get outcome, with no assumptions about the
returned value. A missing key is excluded by a positive own-property
lookup. For an externally supplied descriptor reply, the initial heap
test must be accompanied by a test of the reply itself.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s : State} {l : E .t_object_loc} {name : Text} {c m : T}
  {o : Objects.Object} {v : Objects.Value} {w e a : Bool} {cfg : Input}
  {ctx : Typed.Context} {out : E .t_out} {good : Text.Valid name}

theorem ordinary_all_iff (hs : StateOK s.val) (ready : HeapReplay.Ready s l o c m)
    (ordinary : Ordinary (record o c m)) (valid : Text.Valid name)
    (found : o.own (.string name) = some (.data v w e a)) (cfg : Input) (ctx : Typed.Context) :
    (∀ out, Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key valid)) out) →
      OutputOK (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key valid)) out)) ↔
    Value s.val (.val v) := by
  constructor
  · intro all
    exact (ordinary_output hs ctx l _ v w e a).mp (all _ (current ready ordinary valid found cfg ctx).execution)
  · intro value out run
    have eq := (ordinary_iff hs ready ordinary valid found).mp run
    have same : out = DataGet.result s v w e a := Subtype.ext
      (eq.trans (DataGet.normal hs.clean v w e a).symm)
    rw [same]
    exact (ordinary_output hs ctx l _ v w e a).mpr value

theorem Hosted.query_iff (h : Hosted cfg s good v) :
    Execution.Derives cfg (.expr s cx (F.spec_object_get_2 global (HeapReplay.key good)) out) ↔
    out.val = normalOut s.val (.val v) := by
  obtain ⟨o,c,m,r,methods⟩ := global_ready
  have eq := (r.set_iff good (.fresh v) s).mp h.edit
  subst s
  exact ordinary_iff h.state (r.afterPut good (.fresh v)) (methods.put name (.fresh v))
    good (Objects.Object.own_put ..)

theorem Hosted.query_check (h : Hosted cfg s good v) :
    checkTables s.val = true ↔
    (∀ out, Execution.Derives cfg (.expr s cx (F.spec_object_get_2 global (HeapReplay.key good)) out) →
      OutputOK (.expr s cx (F.spec_object_get_2 global (HeapReplay.key good)) out)) := by
  rw [h.check_iff]
  constructor
  · intro valid out run
    have same : out = DataGet.result s v true true true := Subtype.ext
      ((h.query_iff.mp run).trans (DataGet.normal h.state.clean v true true true).symm)
    exact same.symm ▸ valid
  · exact fun all => all _ h.both.execution

theorem supplied_iff (hs : StateOK s.val) :
    Execution.Derives cfg (.expr s ctx (control s v) out) ↔
    out.val = normalOut s.val (.val v) := by
  constructor
  · intro run
    exact UniqueGet.finish (d:=some (.data v true true true)) (x:=flag true)
      hs.clean .data run (control_eq hs v)
  · intro eq
    have same : out = returned s v := Subtype.ext (eq.trans (returned_eq hs v).symm)
    exact same.symm ▸ execution cfg s ctx v

theorem supplied_check (hs : StateOK s.val) (live : LiveValue s.val v)
    (cfg : Input) (ctx : Typed.Context) :
    payloadOK (.fresh v) = true ↔ (∀ out, Execution.Derives cfg (.expr s ctx (control s v) out) →
      OutputOK (.expr s ctx (control s v) out)) := by
  constructor
  · intro ok out run
    have same : out = returned s v := Subtype.ext
      (((supplied_iff hs).mp run).trans (returned_eq hs v).symm)
    rw [same]
    exact (exact_value hs).mpr (ES5Descriptor_iff (d:=.fresh v) |>.mpr ⟨live,ok⟩)
  · intro all
    have valid := (exact_value hs).mp (all _ (execution cfg s ctx v))
    exact ((ES5Descriptor_iff (s:=s.val) (d:=.fresh v)).mp valid).2

theorem tables_alone_insufficient (cfg : Input) (z : Int) :
    checkTables base.val = true ∧
    payloadOK (.fresh (.primitive (.big z))) = false ∧
    Exposed cfg (read base cx (.primitive (.big z))) :=
  ⟨initial_typed_state.checkTables_iff.mpr initial_tables,rfl,foreign_number cfg z⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
