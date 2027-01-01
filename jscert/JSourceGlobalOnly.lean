import JSourceGlobalDispatch

/-! Existence and uniqueness throughout the ordinary ES5 internal method.
At an existing property whose descriptor includes the proposed changes,
the heap observation and every typed execution agree. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global

variable (cfg : Input) (cx : E .t_execution_ctx)

theorem Global.unchanged {st : E .t_state} {l : E .t_object_loc} {k : E .t_string}
    {fail : E .t_bool} {u : List Nat} {old : Descriptor} {d : Fields}
    (state : StateOK st.val) (here : DescriptorAt st.val l.val u (some old))
    (key : k.val = units u) (hb : fail.val.ok = true)
    (ordinary : slot (getObj st.val l.val) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (inc : Field.contains (Fields.full old) d = true) :
    (∃ o, (getObj st.val l.val).atN 0 = .obj o ∧ define o (.string u) d = some o) ∧
    (∀ out, Execution.Derives cfg (.expr st cx
       (F.spec_object_define_own_prop_4 l k (Field.desc d) fail) out) ↔
      out = F.out_ter_2 st F.true_0) := by
  obtain ⟨o,lookup,found⟩ := here.object
  obtain ⟨ext,probe,he⟩ := Global.extension (l := l) state here
  obtain ⟨hit,untouched,unique⟩ :=
    Field.observe cfg cx (l := l) (k := k) (fail := fail) (ext := ext)
      state.clean here.valid key hb he lookup found inc
  refine ⟨⟨o,lookup,untouched⟩,fun out => ⟨fun run => ?_,fun eq => ?_⟩⟩
  · apply Global.exclusive state here hb ordinary inc run
    change op {} "spec_object_define_own_prop" [l.val,k.val,.fields d,fail.val] = _
    rw [key]
    exact node_eq r788 (by simp [here.valid,text_clean,hb,T.ok])
  · have get : holds (F.object_method_4 F.object_get_own_prop__0
        st l F.builtin_get_own_prop_default_0) :=
      Global.dispatch state here.valid (routedAtom {} r343) (routedAtom {} r132) here.getOwn
    have put : holds (F.object_method_4 F.object_define_own_prop__0
        st l F.builtin_define_own_prop_default_0) :=
      Global.dispatch state here.valid (routedAtom {} r335) (routedAtom {} r125) ordinary
    have read : Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l k)
        (F.ret_2 st (F.full_descriptor_some_1 (Field.attr old)))) :=
      Execution.Derives.red_spec_object_get_own_prop _ _ _ _ _ _ get
        (Execution.Derives.red_spec_object_get_own_prop_1_default _ _ _ _ _ _ hit
          (Execution.Derives.red_spec_object_get_own_prop_2_some_data _ _ _ _ _))
    exact Execution.Derives.red_spec_object_define_own_prop _ _ _ _ _ _ _ _ put
      (Execution.Derives.red_spec_object_define_own_prop_1_default _ _ _ _ _ _ _ _ read
        (Execution.Derives.red_spec_object_define_own_prop_2 _ _ _ _ _ _ _ _ _ _ probe
          ((unique out).mpr eq)))

theorem Global.all_outcomes (y : Values.Binary64) (hy : Bits.isNaN y) (out : E .t_out) :
    Execution.Derives cfg (.expr F.state_initial_0 cx (Global.proposal y) out) ↔
      out = F.out_ter_2 F.state_initial_0 F.true_0 := by
  have state : StateOK F.state_initial_0.val := by rw [Field.initial_value]; exact initial_state
  have here : DescriptorAt F.state_initial_0.val Field.global.val Field.key (some Field.original) :=
    ⟨Global.clean.2,Field.found,Global.facts.1.1⟩
  have clean : F.false_0.val.ok = true := by change no.ok = true; simp [no,flag,T.ok]
  have inc := (Field.contains_iff Bits.q0 y false false false).mpr
    (.inr ⟨Bits.payloads.2.2.2.1,hy⟩)
  rw [Field.includes_iff] at inc
  exact (Global.unchanged cfg cx (l := Field.global) (k := Field.nanKey) (fail := F.false_0)
    state here rfl clean Global.facts.1.2 inc).2 out

theorem Global.never_false (y : Values.Binary64) (hy : Bits.isNaN y) :
    ¬Execution.Derives cfg (.expr F.state_initial_0 cx (Global.proposal y)
        (F.out_ter_2 F.state_initial_0 F.false_0)) :=
  fun run => Field.separate _ Global.clean.1 ((Global.all_outcomes cfg cx y hy _).mp run).symm

/-- The two words and the same disjunction as in SourceGlobal.some_rejection. -/
theorem Global.no_rejection : ¬(
    Execution.Derives cfg (.expr F.state_initial_0 cx (Global.proposal Bits.q0)
      (F.out_ter_2 F.state_initial_0 F.false_0)) ∨
    Execution.Derives cfg (.expr F.state_initial_0 cx (Global.proposal Bits.q1)
      (F.out_ter_2 F.state_initial_0 F.false_0))) := by
  rintro (left | right)
  · exact Global.never_false cfg cx _ Bits.payloads.2.2.2.1 left
  · exact Global.never_false cfg cx _ Bits.payloads.2.2.2.2 right


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Global.unchanged
#print axioms JsProof.JSCert.Source.Global.all_outcomes
#print axioms JsProof.JSCert.Source.Global.never_false
#print axioms JsProof.JSCert.Source.Global.no_rejection
