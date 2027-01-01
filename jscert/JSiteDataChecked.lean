import JSiteDataInitial
import JSiteDataStatement

/-!
Conditional preservation for the concrete global data-property path.
The executable table condition reads only the heap *before* the
statement. The externally edited initial state is distinguished from
the unmodified one in the theorem statements.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 190000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text} {good : Text.Valid name} {cfg : Input} {s : State} {v : Objects.Value}

theorem Hosted.frame (h : Hosted cfg s good v) :
    RecordEdit.Fixed base.val s.val := by
  obtain ⟨o,c,m,r,_⟩ := global_ready
  obtain ⟨n,a⟩ := initial_typed_state.allocation
  have eq := (r.set_iff good (.fresh v) s).mp h.edit
  subst s
  exact RecordEdit.fixed (b:=o.put (.string name) (.fresh v)) a r.found rfl

theorem Hosted.values (h : Hosted cfg s good v) :
    Value s.val (.val v) ↔ Value base.val (.val v) :=
  ⟨fun value => value.later h.frame.symm.later,fun value => value.later h.later⟩

theorem Hosted.es5 (h : Hosted cfg s good v) : ES5Tables s.val ↔ Value base.val (.val v) := by
  obtain ⟨o,c,m,r,_⟩ := global_ready
  have old := initial_tables global.val (bound_record r.found)
  have eq := (r.set_iff good (.fresh v) s).mp h.edit
  subst s
  constructor
  · intro after
    have view := r.afterPut good (.fresh v)
    exact (old.put_iff initial_typed_state r.found name (.fresh v)).mp
      (after global.val (bound_record view.found))
  · exact fun value => (initial_tables.fresh initial_typed_state r.found name value).2.2

theorem Hosted.check_iff (h : Hosted cfg s good v) :
    checkTables s.val = true ↔ OutputOK (evaluation s good v) :=
  (h.state.checkTables_iff.trans h.es5).trans (h.values.symm.trans h.exact.symm)

/-- A read returns the exact installed value with the same pre-state as
    its completion state. Therefore both the stronger heap condition and
    the value domain are valid after this evaluation. -/
structure SafeRead (cfg : Input) (s : State) (good : Text.Valid name) (v : Objects.Value) : Prop where
  source : Invariant.Source .t_stat (statement good).val
  before : checkTables s.val = true
  input : InputOK (evaluation s good v)
  run : Execution.Derives cfg (evaluation s good v)
  certified : Inspection.Certified cfg (evaluation s good v)
  output : OutputOK (evaluation s good v)
  result : (DataGet.result s v true true true).val =
    .node "out_ter" [s.val,Concrete.result "normal" (.val v)]
  preserved : ES5Tables ((DataGet.result s v true true true).val.atN 0)

theorem Hosted.checked_read (table : NoSymbols.Tables cfg) (representable : Text.Representable name)
    (h : Hosted cfg s representable.1 v) (check : checkTables s.val = true) :
    SafeRead cfg s representable.1 v := by
  obtain ⟨input,run,cert,_⟩ := hosted_evaluation table representable h
  have result := DataGet.normal h.state.clean v true true true
  refine ⟨direct_source representable,check,input,run,cert,h.check_iff.mp check,result,?_⟩
  rw [result]
  exact h.state.checkTables_iff.mp check

theorem install_and_read (table : NoSymbols.Tables cfg) (good : Text.Representable name)
    (value : Value base.val (.val v)) :
    ∃ s, Hosted cfg s good.1 v ∧ SafeRead cfg s good.1 v := by
  obtain ⟨s,h⟩ := hosted (v:=v) table good value.linked
  exact ⟨s,h,h.checked_read table good (h.state.checkTables_iff.mpr (h.es5.mpr value))⟩

theorem reject_external (table : NoSymbols.Tables cfg) (good : Text.Representable name)
    (live : LiveValue base.val v) (bad : ¬ Value base.val (.val v)) :
    ∃ s, Hosted cfg s good.1 v ∧ checkTables s.val = false ∧
      Invariant.Source .t_stat (statement good.1).val ∧ Exposed cfg (evaluation s good.1 v) := by
  obtain ⟨s,h⟩ := hosted (v:=v) table good live
  obtain ⟨input,run,checked,exact⟩ := hosted_evaluation table good h
  have invalid : ¬ OutputOK (evaluation s good.1 v) := fun out => bad (h.values.mp (exact.mp out))
  exact ⟨s,h,Bool.eq_false_iff.mpr (fun ok => invalid (h.check_iff.mp ok)),direct_source good,
    ⟨input,run,checked,invalid⟩⟩

theorem x_valid : Text.Representable [120] := ⟨by simp [Text.Valid],by decide⟩

/-- This BigInt is a valid datum in the common value layer. The extra
    condition rejects it specifically at the ES5 boundary. -/
theorem external_big (z : Int) :
    (Datum.big z).WellFormed ∧ ∃ s, Hosted {} s x_valid.1 (.primitive (.big z)) ∧
      checkTables s.val = false ∧ Invariant.Source .t_stat (statement x_valid.1).val ∧
      Exposed {} (evaluation s x_valid.1 (.primitive (.big z))) := by
  refine ⟨trivial,reject_external NoSymbols.defaultTables x_valid (by trivial) ?_⟩
  intro val
  cases val with | primitive p => cases p

/-- A malformed UTF-16 unit fails both checks. A lone surrogate does
    not: it is a representable code unit and an ES5 string. -/
theorem external_bad_text :
    ¬ (Datum.text [65536]).WellFormed ∧ ∃ s, Hosted {} s x_valid.1 (.primitive (.text [65536])) ∧
      checkTables s.val = false ∧ Invariant.Source .t_stat (statement x_valid.1).val ∧
      Exposed {} (evaluation s x_valid.1 (.primitive (.text [65536]))) := by
  have bad : ¬ Text.Representable [65536] := fun h =>
    Nat.lt_irrefl _ (h.1 65536 (.head _))
  refine ⟨bad,reject_external NoSymbols.defaultTables x_valid (by trivial) ?_⟩
  intro val
  cases val with | primitive p => cases p with | string _ valid => exact bad valid

theorem surrogate :
    ∃ s, Hosted {} s x_valid.1 (.primitive (.text [55296])) ∧
      SafeRead {} s x_valid.1 (.primitive (.text [55296])) :=
  install_and_read NoSymbols.defaultTables x_valid
    (.primitive (.string _ ⟨by simp [Text.Valid],by decide⟩))

end JsProof.JSCert.Typed.Invariant.PropertyRead
