import JSourceGlobalFinish

/-! With ordinary get and definition methods, an already contained patch
preserves its target. Neither the patch nor the existing descriptor needs
a numeric value. Extensibility is read from the same object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {x : E .t_ext_expr} {out : E .t_out} {a b : T} {u : List Nat}
  {old : Descriptor} {d : Fields}

variable {l : E .t_object_loc} {k : E .t_string} {fail : E .t_bool}

theorem Global.exclusive (state : StateOK st.val)
    (here : DescriptorAt st.val a u (some old)) (hb : b.ok = true)
    (ordinary : slot (getObj st.val a) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (inc : Field.contains (Fields.full old) d = true)
    (run : Execution.Derives cfg (.expr st cx x out))
    (code : x.val = .node "spec_object_define_own_prop" [a,units u,.fields d,b]) :
    out = F.out_ter_2 st F.true_0 := by
  cases at_spec_object_define_own_prop run code (Script.Global.quiet rfl) with
  | red_spec_object_define_own_prop _ _ ptr key desc throwing impl _ probe next =>
    have eq := (unwrap r788 code).2
    simp only [List.cons.injEq] at eq
    obtain ⟨locEq,keyEq,descEq,failEq,_⟩ := eq
    have hit := ((Script.Global.method _ _ _ _).mp probe).2
    have selector : F.object_define_own_prop__0.val = atom "object_define_own_prop_" :=
      routedAtom {} r335
    rw [locEq,selector] at hit
    apply Global.choose_default state here hb inc next
    change op {} "spec_object_define_own_prop_1"
      [impl.val,ptr.val,key.val,desc.val,throwing.val] = _
    rw [locEq,keyEq,descEq,failEq,hit.trans ordinary]
    exact node_eq r789 (by simp [atom_clean,here.valid,text_clean,hb,T.ok])

theorem Global.dispatch {t : Ty} {method : E (.slot t)} {impl : E t} {key kind : String}
    (state : StateOK st.val) (valid : l.val.ok = true)
    (methodKey : method.val = atom key) (implTag : impl.val = atom kind)
    (hit : slot (getObj st.val l.val) key = atom kind) :
    holds (F.object_method_4 method st l impl) := by
  apply (Script.Global.method _ _ _ _).mpr
  rw [methodKey,implTag]
  exact ⟨by simp [atom_clean,state.clean,valid],hit.symm⟩

theorem Global.extension (state : StateOK st.val) (here : DescriptorAt st.val l.val u (some old)) :
    ∃ ext : E .t_bool, holds (F.object_extensible_3 st l ext) ∧ ext.val.ok = true := by
  obtain ⟨o,lookup,_⟩ := here.object
  have hit : slot (getObj st.val l.val) "object_extensible_" = flag o.extensible := by
    rw [slot,lookup]
    rfl
  obtain ⟨ext,tag⟩ : ∃ ext : E .t_bool, ext.val = flag o.extensible := by
    cases o.extensible
    · exact ⟨F.false_0,compute_eq (xs := []) r286 rfl rfl⟩
    · exact ⟨F.true_0,compute_eq (xs := []) r996 rfl rfl⟩
  have clean : ext.val.ok = true := by rw [tag]; simp [flag,T.ok]
  refine ⟨ext,?_,clean⟩
  change op {} "object_extensible" [st.val,l.val,ext.val] = yes
  rw [routedCompute {} [st.val,l.val,ext.val] r337 (three_ok state.clean here.valid clean)]
  change flag (slot (getObj st.val l.val) "object_extensible_" == ext.val) = yes
  rw [hit,tag,yes,Bits.flag_eq,T.beq_iff]


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Global.exclusive
#print axioms JsProof.JSCert.Source.Global.dispatch
#print axioms JsProof.JSCert.Source.Global.extension
