import FlowClassGeneratorClone

/-! A new generator closes over the fresh matcher. Its allocation
    occurs on the very heap left by the lastIndex transfer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def generate (p : Pattern) (s : Text) (g : Bool) : Plan (Capture × ObjectId) :=
  (checked p s g).bind fun record =>
  (heapCell.embed (StringScripts.StringFlow.allocate (proto prototype))).bind fun id =>
    .done (record,id)

def launched (g : Bool) := {(matcher g).2 with heap := (RegExpWord.launch g).2}

theorem generate_iff {p c t} : Runs machine (generate p s g) initial (c,i) t ↔
    Cloned p s g (clone p s g) ∧ c = clone p s g ∧
    i = RegExpWord.generatorId ∧ t = launched g := by
  rw [generate,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,second⟩
    obtain ⟨ok,rfl,rfl⟩ := checked_iff.mp first
    obtain ⟨j,u,made,done⟩ := Runs.bind_iff.mp second
    cases done
    have eq : (RegExpWord.generatorId,launched g) = (i,t) :=
      Option.some.inj ((RegExpMatch.SpeciesFlow.reserve ..).symm.trans
        (Flow.Linear.runs_iff.mp made))
    exact ⟨ok,rfl,congrArg Prod.fst eq.symm,congrArg Prod.snd eq.symm⟩
  rintro ⟨ok,rfl,rfl,rfl⟩
  exact ⟨_,_,checked_iff.mpr ⟨ok,rfl,rfl⟩,.bind
    (Flow.Linear.runs_iff.mpr (RegExpMatch.SpeciesFlow.reserve ..)) .done⟩

theorem separate {p c t} (hit : Runs machine (generate p s g) initial (c,i) t) :
    (original g).1 ≠ c.id ∧ c.realm.heap.node i = none ∧ t.heap.node i = some (proto prototype) := by
  obtain ⟨ok,rfl,rfl,rfl⟩ := generate_iff.mp hit
  exact ⟨Ne.symm ok.separate,(matcher g).2.heap.allocate_fresh (proto prototype),
    (matcher g).2.heap.node_allocate (proto prototype)⟩

end JsProof.Test262.RegExpIterator.CloneFlow
