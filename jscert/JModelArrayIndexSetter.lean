import JModelArrayIndexProperties
import Test262ArrayWritableProbe

/-!
The receiver shadows the prototype getter. Its setter writes the backing
property using an ordinary receiver operation. Each successful trial
preserves the accessor and changes no other object. In particular the
backing key cannot alias the tested key, even for a hand-built program.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.IndexSetter
open Objects Test262
open ArrayLengthRestore (Memory)
open ArrayWritableProbe (call accessor)
open ArrayLengthVM (Run fire run_iff)
variable {p : ArrayWritableProbe.Program} {h t : Memory} {v : Objects.Value}

def Own (p : ArrayWritableProbe.Program) (h : Memory) : Prop :=
  ∃ o, h.node 1 = some o ∧ o.own p.key = some accessor

theorem installed (ok : IndexLayout.Setup true p.inherited p.index h) : Own p h := by
  obtain ⟨_,o,_,node,_,slot⟩ := IndexLayout.descriptors ok
  exact ⟨o,node,slot⟩

def Through (p : ArrayWritableProbe.Program) (v : Objects.Value) (h t : Memory) : Prop :=
  ArrayIndexVM.Write (call p) h 1 p.key v (.object 1) 4 (.normal true,t)

theorem dispatch (own : Own p h) :
    Through p v h t ↔ Run (fire (call p) 9 (.object 1) [v]) h (.normal (.primitive .undef),t) := by
  obtain ⟨o,node,slot⟩ := own
  have lookup : Objects.Search h 1 p.key 4 (some ⟨1,accessor⟩) := .own node slot
  rw [Through,ArrayIndexVM.write_iff,Objects.set_iff,Objects.set,lookup.run,
    run_iff,fire,Flow.Linear.emit_effect,Option.some.injEq]
  change some (Outcome.map (fun _ => true) (ArrayWritableProbe.setter p v h)) =
    some (.normal true,t) ↔ ArrayWritableProbe.setter p v h = (.normal (.primitive .undef),t)
  unfold ArrayWritableProbe.setter
  cases PlainReceiver.wrote ArraySize.inert h 1 p.back v 4 with
  | none => constructor <;> intro bad <;> cases bad
  | some u => constructor <;> intro step <;> cases step <;> rfl

theorem backing (own : Own p h) :
    Through p v h t ↔ ArrayIndexVM.Write ArraySize.inert h 1 p.back v (.object 1) 4 (.normal true,t) := by
  rw [dispatch own,run_iff,fire,Flow.Linear.emit_effect,Option.some.injEq,ArrayIndexVM.write_iff]
  exact ArrayWritableProbe.setter_iff

theorem ordinary {k : Key}
    (ok : ArrayIndexVM.Write ArraySize.inert h 1 k v (.object 1) 4 (.normal true,t)) :
    Objects.WriteData h k v (.object 1) (.normal true,t) := by
  obtain ⟨_,_,write⟩ := ArrayIndexVM.write_iff.mp ok
  generalize eq : (Objects.Completion.normal true,t) = result at write
  generalize desc : Option.map Found.descriptor _ = field at write
  cases write with
  | absent w | data w => cases eq; exact w
  | readonly | missing | setter => cases eq

def Changed (p : ArrayWritableProbe.Program) (v : Objects.Value) (h t : Memory) : Prop :=
  ∃ o e c, h.node 1 = some o ∧ o.own p.key = some accessor ∧ p.key ≠ p.back ∧
    t = h.setNode 1 (o.put p.back (.data v true e c))

theorem changed (own : Own p h) (ok : Through p v h t) : Changed p v h t := by
  have data := ordinary ((backing own).mp ok)
  obtain ⟨o,node,slot⟩ := own
  generalize eq : (Objects.Completion.normal true,t) = result at data
  generalize obj : Objects.Value.object 1 = receiver at data
  cases data with
  | replace found old =>
    cases eq
    cases obj
    cases (Option.some.inj (node.symm.trans found))
    refine ⟨_,_,_,node,slot,?_,rfl⟩
    intro same
    rw [same,old] at slot
    cases slot
  | create found missing _ =>
    cases eq
    cases obj
    cases (Option.some.inj (node.symm.trans found))
    refine ⟨_,true,true,node,slot,?_,rfl⟩
    intro same
    rw [same,missing] at slot
    cases slot
  | _ => cases eq

theorem Changed.effect (step : Changed p v h t) :
    Own p t ∧ (∀ j, j ≠ 1 → t.node j = h.node j) ∧
    ∃ o next e c, h.node 1 = some o ∧ t.node 1 = some next ∧
      next.own p.back = some (.data v true e c) ∧
      ∀ key, key ≠ p.back → next.own key = o.own key := by
  obtain ⟨o,e,c,node,slot,ne,rfl⟩ := step
  have here := Heap.node_setNode node (o.put p.back (.data v true e c))
  exact ⟨⟨_,here,(o.own_put_other ne _).trans slot⟩,fun _ neq => Heap.node_setNode_other _ neq _,
    o,_,e,c,node,here,o.own_put _ _,fun _ neq => o.own_put_other neq _⟩

theorem Changed.getter (step : Changed p v h t) (receiver : Objects.Value) :
    Run (fire (call p) 8 receiver []) t (.normal v,t) ∧
      ArrayLengthVM.Read (call p) t 1 p.key receiver 1 (.normal v,t) := by
  obtain ⟨⟨o,node,slot⟩,_,_,next,_,_,_,found,stored,_⟩ := step.effect
  have data : Get ArraySize.inert t 1 p.back (.object 1) 4 (.normal v,t) :=
    ⟨_,.own found stored,.data⟩
  have fired : call p 8 receiver [] t = (.normal v,t) := by
    rw [call,get_iff.mp data]
    rfl
  constructor
  · rw [run_iff,fire,Flow.Linear.emit_effect,fired]
  · rw [ArrayLengthVM.read_iff,← fired]
    exact ⟨_,.own node slot,.getter⟩

end JsProof.JSCert.Registered.IndexSetter
