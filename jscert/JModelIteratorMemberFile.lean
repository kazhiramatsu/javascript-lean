import JModelIteratorMemberLength

/-!
Each profile branch starts with its own harness in the ES2025 array realm. The species metadata branch materializes the descriptor before it can probe the getter's own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorMembersClient
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open IteratorMembers (Site arrayId protoId speciesKey getterId speciesDesc invoke world
  fromSpecies newThis Reads)
open Flow.Linear (Cell emit)

open IteratorMembers (scopeKey listId)

def locate : Site → Code World Unit
  | .species _ => descriptor.bind fun i => demand i (key "get") (.object getterId)
  | .data m _ => demand protoId (key m.name) (.object m.id)
  | .unscopables => demand protoId scopeKey (.object listId)

theorem found (s : Site) : Ends (locate s) original () s.source := by
  cases s with
  | species =>
    exact AsyncMachine.bind.mpr ⟨_,_,descriptor_run IteratorMembers.installed,
      (demand_iff IteratorMembers.installed.getter).mpr ⟨rfl,rfl⟩⟩
  | data m _ => exact (demand_iff (IteratorMembers.method m).1).mpr ⟨rfl,rfl⟩
  | unscopables => exact (demand_iff IteratorMembers.scope_holder.1).mpr ⟨rfl,rfl⟩

def inspect (s : Site) (q : Probe) : Code World Unit :=
  (locate s).bind fun _ => IteratorReflection.probe s.owner s.field q

theorem inspect_iff {s : Site} {q : Probe} {t : World} :
    Ends (inspect s q) original () t ↔ IteratorMembers.inspect s q = some t := by
  rw [inspect,AsyncMachine.bind,IteratorMembers.inspect]
  constructor
  · rintro ⟨⟨⟩,_,ran,done⟩
    obtain ⟨_,rfl⟩ := AsyncMachine.unique (found s) ran
    exact IteratorReflection.probed.mp done
  · intro ok
    exact ⟨(),_,found _,IteratorReflection.probed.mpr ok⟩

def initial : IteratorMembers.Program → World
  | .getter => world false .plain
  | _ => original

def code : IteratorMembers.Program → Code World Unit
  | .check s q => inspect s q
  | .getter => getter
  | .accessor => accessor
  | .length x n => length x n

variable {p : IteratorMembers.Program} {t : World}

theorem executed : Ends (code p) (initial p) () t ↔ IteratorMembers.Complete t p := by
  cases p with
  | check => rw [← IteratorMembers.run_iff]; exact inspect_iff
  | length => rw [← IteratorMembers.run_iff]; exact length_iff
  | getter =>
    refine ⟨?_,getter_run⟩
    intro ran
    have eq := (AsyncMachine.unique ran (getter_run IteratorMembers.returned)).2
    rw [eq]
    exact IteratorMembers.returned
  | accessor =>
    refine ⟨?_,accessor_run⟩
    intro ran
    have eq := (AsyncMachine.unique ran (accessor_run IteratorMembers.tested)).2
    rw [eq]
    exact IteratorMembers.tested

def Tested (helpers : Bool) (p : IteratorMembers.Program) :=
  p.helper = helpers ∧ ∃ t, Ends (code p) (initial p) () t

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {helpers strict : Bool} :
    IteratorMembers.Pass helpers strict src ↔
    Accepted sys w IteratorMembers.lexAll IteratorMembers.parse strict src (Tested helpers) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => executed.symm)))

end JsProof.JSCert.Registered.IteratorMembersClient
