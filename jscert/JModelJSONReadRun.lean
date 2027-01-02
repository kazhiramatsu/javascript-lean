import JModelJSONParsed
import JModelJSONRevive
import Test262JSONLive

/-!
Reuse the consuming JSON reader both in the fresh parse heap and in
a preconfigured realm. The input record determines the operation table
and the initial extension. Both editions must agree on the entire result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONReadRun
open Test262 Objects
open GeneratorMeta (V Store)
open Values (Text)
open AsyncMachine (Ends)
variable {S : Type}

def Actual (live : Store) (xs : Text) (v : V) (h : Store) :=
  ∃ src, GeneratorMeta.ascii src = xs ∧ Ends (ModuleJSONRead.data src) live v h

theorem actual {live xs v h} : Actual live xs v h ↔ JSONAmbient.Actual live xs v h := by
  constructor
  · rintro ⟨src,eq,run⟩
    obtain ⟨rest,read,done⟩ := ModuleJSONRead.data_iff.mp (AsyncMachine.relation.mp run)
    exact ⟨src,rest,eq,read,done⟩
  · rintro ⟨src,rest,eq,read,done⟩
    exact ⟨src,eq,AsyncMachine.relation.mpr (ModuleJSONRead.data_iff.mpr ⟨rest,read,done⟩)⟩

def Live (live : Store) (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Store → Outcome S V → Prop) : Prop :=
  ∃ root h out, JSONShift.Validated body ∧ Actual live body root h ∧
    JSONRevive.Both (make h) 64 0 (JSONReviver.initial h extra) root out ∧ observe root h out

theorem live {prior body} {extra : S} {make observe} :
    Live prior body extra make observe ↔ JSONLive.Execution prior body extra make observe :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr JSONShift.validated (and_congr actual (and_congr JSONRevive.both .rfl))

def Fresh (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Outcome S V → Prop) : Prop :=
  ∃ root input out, JSONParsed.Parsed body (.normal root input) ∧ JSONHeap.Created input ∧
    JSONRevive.Both (make input) 64 0 (JSONReviver.initial input extra) root out ∧ observe root out

theorem fresh {body} {extra : S} {make observe} :
    Fresh body extra make observe ↔ JSONReviver.Execution body extra make observe :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr JSONParsed.parsed (and_congr .rfl (and_congr JSONRevive.both .rfl))

end JsProof.JSCert.Registered.JSONReadRun
