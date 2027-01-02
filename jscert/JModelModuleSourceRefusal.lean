import JModelModuleSourceTrap
import JModelModuleSourceDenials

/-!
The import sites occur in the script's ordinary, phased, multiline
order. The graph stores the phased file first. All real host calls
below use one host and happen before linking. The queue's three error
labels belong to the assertion model and do not constrain host IDs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceRefusal
open Test262 Test262.ModuleSourceRefusal
open Flow (Runs System)
open SourceLoad (Edge refusal_iff)
variable {W Q R : Type} {sys : System W Q R} {s : W} {g : Graph} {c : Contents}

def Evidence (sys : System W Q R) (s : W) (g : Graph) (c : Contents) :=
  SourceGuard.Files sys s g c ∧ ModuleSourceBinding.unique g.files = true ∧
  c.trap.path = g.gate.name ∧
  Edge c.program.ordinary g.ordinary g.gate.name .ordinary c.ordinary ∧
  Edge c.program.phased g.phased g.gate.name .phased c.phased ∧
  Edge c.program.multiline g.multiline g.gate.name .multiline c.multiline ∧
  ∀ t, ∃ first last, SourceDenials.Session t first last

theorem evidence_iff : Evidence sys s g c ↔ Verified g c := by
  rw [Evidence,SourceGuard.files_iff,refusal_iff,refusal_iff,refusal_iff]
  constructor
  · rintro ⟨sources,names,gate,a,b,d,steps⟩
    exact ⟨sources,names,gate,SourceTrap.missing _,a,b,d,rfl,rfl,
      fun t => SourceDenials.session_iff.mp (steps t)⟩
  · intro v
    exact ⟨v.read,v.distinct,v.self,v.first,v.second,v.third,
      fun t => SourceDenials.session_iff.mpr (v.sequence t)⟩

def ban (id : Nat) : Host := fun _ path => if path = denied then some id else none

def Denies (link : W → Status × W) (i : Importer) (id : Nat) (state : W) :=
  Runs (SourceLoad.machine (ban id)) (SourceLoad.program link (requests i)) state (.denied id) state

theorem preempted (h : Evidence sys s g c) (fresh : g.gate.name ≠ denied)
    {σ : Type} (link : σ → Status × σ) (id : Nat) (state : σ) :
    Denies link c.ordinary id state ∧ Denies link c.phased id state ∧
    Denies link c.multiline id state ∧ allowed (.denied id) = true ∧
    allowed .syntaxError = false ∧ allowed .linked = false := by
  obtain ⟨_,_,_,a,b,d,_⟩ := h
  have gate : ban id .evaluation g.gate.name = none := ite_eq_right fresh
  have refusal (p : DynamicSource.Phase) : ban id p denied = some id := ite_eq_left rfl
  exact ⟨SourceLoad.blocked a state link gate (refusal _),
    SourceLoad.blocked b state link gate (refusal _),SourceLoad.blocked d state link gate (refusal _),
    rfl,rfl,rfl⟩

def Observation (sys : System W Q R) (s : W) (files : List Modules.File) : Prop :=
  ∃ g c, files = Graph.files g ∧ Evidence sys s g c

theorem file (sys : System W Q R) (s : W) (files : List Modules.File) :
    ModuleSourceRefusal.Pass files ↔
    Observation sys s files := by
  unfold Observation
  constructor
  · rintro ⟨g,c,eq,h⟩; exact ⟨g,c,eq,evidence_iff.mpr h⟩
  · rintro ⟨g,c,eq,h⟩; exact ⟨g,c,eq,evidence_iff.mp h⟩

end JsProof.JSCert.Registered.SourceRefusal
