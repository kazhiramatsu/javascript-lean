import FlowClassStringCodeAliasCapture

/-! The static method value is callable, has its own length, and is present as an own property of the constructor. Resolve the inherited query on the constructor separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeAlias.AliasFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V get get_effect)
open StringCodes (Method)
open StringCodes.CodesFlow (resolve resolve_iff reference reference_iff inputs_iff applyMethod apply_iff)
open StringCalls.ArgumentFlow (input)
open PrimitiveHome (key)
open Values (Text)

def measured (m : Method) : Code Unit :=
  (resolve m).bind fun _ =>
  (get m.id (key "length")).bind fun length =>
  (expectTrue (decide (length = .normal (GeneratorMeta.num 1)))).bind fun _ =>
  (reference 35 (key "hasOwnProperty") 40).bind fun _ =>
  .read fun h => fetch (h.node 35) fun ctor =>
    expectTrue (visible 35 (key m.name) && (ctor.own (key m.name)).isSome)

theorem measured_runs (m : Method) :
    Runs machine (measured m) initial () initial := by
  obtain ⟨resolved,len,_⟩ := linked m
  refine Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr resolved,Flow.Linear.joined.mpr
    ⟨_,_,(get_effect ..).trans (StringScripts.lookup_iff.mpr len),Runs.bind_iff.mpr
      ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,reference_iff.mpr inherited,?_⟩⟩⟩⟩
  rw [Flow.Linear.runs_iff]
  cases m <;> rfl

def traits (m : Method) (tag : Text) (arity : Nat) : Code Unit :=
  (measured m).bind fun _ =>
    expectTrue (decide (IntrinsicType.typeOf callable (.object m.id) = .primitive (.text tag) ∧
      arity = 1))

theorem traits_iff {m tag n t} :
    Runs machine (traits m tag n) initial () t ↔ Metadata m tag n ∧ t = initial := by
  rw [traits,Flow.Linear.runs_iff,sequence,Flow.Linear.runs_iff.mp (measured_runs m)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,(Confirms.test ..).run]
  constructor
  · rintro ⟨yes,same⟩
    obtain ⟨type,arity⟩ := of_decide_eq_true yes
    exact ⟨⟨linked m,type,inherited,owns m,arity⟩,same⟩
  rintro ⟨⟨_,type,_,_,arity⟩,same⟩
  exact ⟨decide_eq_true ⟨type,arity⟩,same⟩

end JsProof.Test262.StringCodeAlias.AliasFlow
