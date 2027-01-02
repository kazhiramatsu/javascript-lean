import JModelModuleSourcePaths

/-!
Two paths to one leaf, checked against the script's own expected
constructor names. A rejection at each distinct call site must be
observed and handled before the listener can report success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceIndirect
open Test262 Test262.ModuleSourceIndirect
open Flow (System Runs)
open Modules (File)
open GoalRead (readAs)
variable {W Q R : Type} {sys : System W Q R} {s : W} {root bridge leaf : File}
  {p : ModuleSourceIndirect.Program} {dep : Import} {m : Modules.Record}

def Evidence (sys : System W Q R) (s : W) (root bridge leaf : File)
    (p : ModuleSourceIndirect.Program) (dep : Import) (m : Modules.Record) :=
  (∀ strict, Runs sys (readAs (Runtime.tokenize strict) Read.script root.source) s p s) ∧
  ModuleRead.Read sys Read.dependency bridge s dep s ∧
  Runs sys (readAs Modules.tokenizeModule SourcePaths.body leaf.source) s m s ∧
  ModuleSourceBinding.unique [root,bridge,leaf] = true ∧
  (p.direct.path = leaf.name ∧ p.indirect.path = bridge.name ∧ dep.path = leaf.name) ∧
  m.requests = [] ∧
  ModuleDynamic.Cause.noSource.name = some p.direct.expected ∧
  ModuleDynamic.Cause.noSource.name = some p.indirect.expected ∧
  ∀ t, ∃ a b n, SourceThrows.Session t a b n

theorem evidence_iff : Evidence sys s root bridge leaf p dep m ↔
    Verified root bridge leaf p dep m := by
  rw [Evidence,ModuleRead.read_iff,and_iff_left rfl,SourcePaths.leaf_iff]
  constructor
  · rintro ⟨read,parsed,body,names,links,empty,one,two,steps⟩
    exact ⟨fun strict => SourcePaths.script_iff.mp (read strict),parsed,body,names,links,empty,
      fun _ api state => DynamicSourceComposition.resume_iff.mp
        (SourcePaths.absent api state dep m).1,
      fun _ api state => SourcePaths.through_iff.mp (SourcePaths.absent api state dep m).2,
      ⟨one,two⟩,fun t => SourceThrows.session_iff.mp (steps t)⟩
  · intro h
    exact ⟨fun strict => SourcePaths.script_iff.mpr (h.script strict),h.wrapper,h.javascript,h.unique,
      h.edges,h.closed,h.assertions.1,h.assertions.2,
      fun t => SourceThrows.session_iff.mpr (h.callbacks t)⟩

theorem distinct (h : Evidence sys s root bridge leaf p dep m)
    (t : ModuleSourceThrows.Timing) :
    ∃ a b n, SourceThrows.Session t a b n ∧
      b.engine.lookup 2 ≠ b.engine.lookup 9 ∧ b.engine.queue = [] ∧
      b.engine.unhandled = [] ∧ b.reports = 1 := by
  obtain ⟨a,b,n,ran⟩ := h.2.2.2.2.2.2.2.2 t
  refine ⟨a,b,n,ran,?_⟩
  obtain ⟨_,tail,_,_,_,reported,_,first,second,clean⟩ := ran
  rw [first,second]
  exact ⟨(fun h => by cases h),tail.2,clean,reported⟩

def Observation (sys : System W Q R) (s : W) (files : List File) : Prop :=
  ∃ root bridge leaf p dep m, files = [root,bridge,leaf] ∧
      Evidence sys s root bridge leaf p dep m

theorem file (sys : System W Q R) (s : W) (files : List File) :
    ModuleSourceIndirect.Pass files ↔
    Observation sys s files := by
  unfold Observation
  constructor
  · rintro ⟨_,_,_,_,_,_,eq,h⟩; exact ⟨_,_,_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨_,_,_,_,_,_,eq,h⟩; exact ⟨_,_,_,_,_,_,eq,evidence_iff.mp h⟩

end JsProof.JSCert.Registered.SourceIndirect
