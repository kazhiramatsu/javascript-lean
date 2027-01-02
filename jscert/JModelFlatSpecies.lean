import JModelFlatSpeciesStep

/-!
One receiver is shared by the baseline species check and all follow-up
accessors. The custom constructor path exposes both counter writes and
the completion delivered to its descriptor assertions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatSpecies
open Test262 ArraySegment
open Test262.ArrayFlatSpecies
open Test262.ArrayFlat (Term)
open IteratorCells (Memory)
variable {z : Memory}

def baseline (items want : Term) (gs : List Getter) : Part Memory :=
  start items fun i => allocate IteratorCells.plain fun owner =>
    thenNext (visit i (.object owner) (direct true) (.array want)) (chain i gs true)

theorem baseline_iff {items want gs} :
    (baseline items want gs).seen initial z ↔ Getters items want gs z := by
  constructor
  · rintro ⟨i,h,first,owner,t,fresh,u,hit,tail⟩
    exact ⟨i,h,owner,t,u,first,fresh,visit_iff.mp hit,chain_iff.mp tail⟩
  · rintro ⟨i,h,owner,t,u,first,fresh,hit,tail⟩
    exact ⟨i,h,first,owner,t,fresh,u,visit_iff.mpr hit,chain_iff.mpr tail⟩

theorem baseline_run {items want gs} :
    (baseline items want gs).run initial = getters items want gs := by
  change ((input initial items).bind fun (i,h) =>
    let (owner,t) := h.allocate IteratorCells.plain
    (cycle t i (.object owner) (direct true) (.array want)).bind (chain i gs true).run) = _
  unfold getters
  cases input initial items with
  | none => rfl
  | some v =>
    obtain ⟨i,h⟩ := v
    obtain ⟨owner,t,hit⟩ : ∃ i t, h.allocate IteratorCells.plain = (i,t) := ⟨_,_,rfl⟩
    dsimp only [Option.bind,bind,Bind.bind]
    rw [hit]
    cases cycle t i (.object owner) (direct true) (.array want) with
    | none => rfl
    | some _ => exact chain_run

def constructed (items : Term) (p : Custom) : Part Memory :=
  start items fun i =>
  thenNext (counter true "called" p.getterStart) <|
  thenNext (counter true "ctorCalled" p.constructorStart) <|
  allocate holder fun owner =>
    route i (.object owner) (custom p) p.check p.Holds (fun ok => custom_checked ok)

theorem constructed_iff {items p} :
    (constructed items p).seen initial z ↔ Custom.Completed items p z := by
  constructor
  · rintro ⟨i,h,first,t,a,u,b,owner,w,fresh,rest⟩
    obtain ⟨g,out,set,ran,test⟩ := route_iff.mp rest
    exact ⟨i,h,t,u,owner,w,g,out,first,a,b,fresh,set,ran,test⟩
  · rintro ⟨i,h,t,u,owner,w,g,out,first,a,b,fresh,set,ran,test⟩
    exact ⟨i,h,first,t,a,u,b,owner,w,fresh,route_iff.mpr ⟨g,out,set,ran,test⟩⟩

def program : ArrayFlatSpecies.Program → Part Memory
  | .primitive xs last want => probes last want xs
  | .getters items want gs => baseline items want gs
  | .custom items p => constructed items p

theorem observations {p} : (program p).seen initial z ↔ Done z p := by
  cases p with
  | primitive => exact probes_seen
  | getters => exact baseline_iff
  | custom => exact constructed_iff

theorem execution (p) : (program p).run initial = ArrayFlatSpecies.run p := by
  cases p with
  | primitive => exact probes_run
  | getters => exact baseline_run
  | custom => rfl

theorem trace {p} : Trace (program p) initial z ↔ ArrayFlatSpecies.run p = some z := by
  rw [trace_iff,execution]

theorem replay {f} (p : ArrayFlatSpecies.Program) (ok : verify f p = true) :
    Replay (some initial) (program p) := by
  have yes := (Bool.and_eq_true_iff.mp ok).2
  cases hit : ArrayFlatSpecies.run p with
  | none => rw [hit] at yes; cases yes
  | some z =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {f : Flavor}
    {mode : Bool} {src : String} :
    Pass f mode src ↔ Accepted sys w lexAll parse mode src (fun p =>
      p.flavor = f ∧ ArrayFlat.HasMethod initial true (Assignments.ascii "function") ∧
        ∃ z, (program p).seen initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun _ => observations.symm

end JsProof.JSCert.Registered.FlatSpecies
