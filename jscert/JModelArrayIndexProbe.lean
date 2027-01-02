import JModelArrayIndexRestore

/-!
Source to VM traces for verifyWritable followed by verifyProperty.
Do not conflate testing deletability of the own entry with cleanup
of the prototype entry. Only the second removal can change the heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.IndexSetter
open Objects Test262
open ArrayWritableProbe (call accessor)
open ArrayLengthRestore (Memory)
open IndexLayout (Setup Clean Enumerated)
open Arrays.Barrier (value)
open ArrayLengthVM (Run fire run_iff)
variable {p : ArrayWritableProbe.Program} {h t z : Memory}

def Trial (p : ArrayWritableProbe.Program) (t z : Memory) : Prop :=
  (∃ a b, Run (fire (call p) 8 (.primitive .undef) []) t (.normal a,t) ∧
    ArrayLengthVM.Read (call p) t 1 p.key (.object 1) 4 (.normal b,t) ∧
    Test262.Properties.same b a = true) ∧
    ArrayLengthVM.Read (call p) t 1 p.key (.object 1) 4 (.normal (value p.stored),t) ∧
    (∃ o, t.node 1 = some o ∧ (o.own p.key).isSome = true) ∧
    (∃ proposed u, DescriptorScripts.trial (value p.stored) = some proposed ∧
      proposed ≠ value p.stored ∧ Through p proposed t u ∧
      ArrayLengthVM.Read (call p) u 1 p.back (.object 1) 4 (.normal proposed,u) ∧
      Through p (value p.stored) u z ∧
      ArrayLengthVM.Read (call p) z 1 p.back (.object 1) 4 (.normal (value p.stored),z))

theorem trial_iff : Trial p t z ↔ ArrayWritableProbe.Probed p t z := by
  refine and_congr (exists_congr fun a => exists_congr fun b =>
    and_congr ?_ (and_congr ArrayLengthVM.read_iff Iff.rfl))
    (and_congr ArrayLengthVM.read_iff (and_congr_right fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr ArrayIndexVM.write_iff (and_congr ArrayLengthVM.read_iff
          (and_congr ArrayIndexVM.write_iff ArrayLengthVM.read_iff))))
  rw [run_iff,fire,Flow.Linear.emit_effect,Option.some.injEq]

def Observed (p : ArrayWritableProbe.Program) (h : Memory) : Prop :=
  ∃ o ks, h.node 1 = some o ∧ o.own p.key = some accessor ∧
    o.own p.back = some (.fresh (value p.stored)) ∧ Arrays.lengthOf o = some (p.index+1,true) ∧
    Enumerated h 1 ks ∧ ((Nat.toDigits 10 p.index).map Char.toNat) ∉ ks ∧
    Run (ArrayIndexVM.erase 1 p.key) h (.normal false,h) ∧
    p.enumerable = false ∧ p.configurable = false

theorem observed_iff : Observed p h ↔ ArrayWritableProbe.Confirmed p h :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr IndexLayout.enumerated_iff (and_congr_right fun _ =>
        and_congr ArrayIndexVM.erase_iff Iff.rfl)

def Checked (p : ArrayWritableProbe.Program) : Prop :=
  ∃ h t z final, Setup true p.inherited p.index h ∧
    Through p (value p.stored) h t ∧ Trial p t z ∧ Observed p z ∧ Clean z p.index final

theorem checked_iff : Checked p ↔ ArrayWritableProbe.Verified p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr IndexLayout.setup_iff (and_congr ArrayIndexVM.write_iff
      (and_congr trial_iff (and_congr observed_iff IndexLayout.clean_iff)))

theorem history (ok : Checked p) :
    ∃ h t u final proposed, Setup true p.inherited p.index h ∧
      Through p (value p.stored) h t ∧ Trial p t t ∧
      DescriptorScripts.trial (value p.stored) = some proposed ∧ proposed ≠ value p.stored ∧
      Changed p (value p.stored) h t ∧ Changed p proposed t u ∧ Changed p (value p.stored) u t ∧
      (∀ receiver, ArrayLengthVM.Read (call p) u 1 p.key receiver 1 (.normal proposed,u) ∧
        ArrayLengthVM.Read (call p) t 1 p.key receiver 1 (.normal (value p.stored),t)) ∧
      Observed p t ∧ Clean t p.index final ∧ final.node 1 = t.node 1 ∧
      (∀ i, i ≠ 1 → i ≠ 6 → final.node i = h.node i) := by
  obtain ⟨h,t,z,final,setup,assign,probe,endpoints,clean⟩ := ok
  obtain ⟨proposed,u,chosen,ne,set,_,undo,_⟩ := probe.2.2.2
  have start := installed (p := p) setup
  have same := restored start assign set undo
  subst z
  have first := changed start assign
  have second := changed first.effect.1 set
  have third := changed second.effect.1 undo
  exact ⟨h,t,u,final,proposed,setup,assign,probe,chosen,ne,first,second,third,
    fun r => ⟨(second.getter r).2,(third.getter r).2⟩,endpoints,clean,clean.2.1,
    fun i other notParent =>
      (IndexLayout.clean_frame clean i notParent).trans (first.effect.2.1 i other)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {mode : Bool} {src : String} :
    ArrayWritableProbe.Pass mode src ↔
      Accepted sys s ArrayWritableProbe.lexAll ArrayWritableProbe.parse mode src Checked :=
  Series.file fun _ => checked_iff.symm

end JsProof.JSCert.Registered.IndexSetter
