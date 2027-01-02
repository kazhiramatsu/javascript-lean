import FlowKeyedProbeSeries
import Test262KeyedInsert

/-!
Read the prototype and its original method before the helper runs.
The primordial helper destructively probes the property, then the name,
then the length. All three operations share the same local heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertComposition
open Values Objects Flow.Linear KeyedInsert
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Reply Leaf Base)
open KeyedTableComposition (expect)
open KeyedShape (Helper)
open KeyedGate (Trace)
open KeyedProbe (discard)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {site : Site} {c : Claim}
  {xs ys : List Command} {p : KeyedInsert.Program} {use : Helper} {strict : Bool}


open KeyedProbe (trial)

def locate (a : Site) : Query.Op Unit :=
  (expect realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto)).bind fun _ =>
  expect realm a.proto a.property (.object a.id)

theorem locate_iff :
    Query.eval (locate site) = some () ↔
      ClassBoxed.Data realm (KeyedTable.ctor site.owner.kind) (key "prototype") (.object site.proto) ∧
      ClassBoxed.Data realm site.proto site.property (.object site.id) := by
  rw [locate,Query.then_iff,KeyedProbe.expect_iff,KeyedProbe.expect_iff]

def test (a : Site) : Claim → Query.Op Unit
  | .own p q => discard start (trial a.id (.string p) q)
  | .ordinary answer c => insist (decide (Value.primitive answer = str "function")) <|
    discard start (trial a.proto a.property c.probe)
  | .primordial name len c =>
    discard start <|
    (trial a.proto a.property c.probe).bind fun _ =>
    (trial a.id (key "name") (assertion c name)).bind fun _ =>
    trial a.id (key "length") (assertion c len)

theorem trial_eq (i : ObjectId) (k : Key) (q : Probe) (h : GeneratorMeta.World) :
    store (trial i k q) h = check h i k q := by
  rw [trial,store_bind,GeneratorMetaComposition.probe_eq,check];rfl

theorem trial_iff {h t : GeneratorMeta.World} {k : Key} {q : Probe} (slots : h.slots = []) :
    check h i k q = some t ↔ Check h i k q t := by
  rw [← trial_eq,← store_trace]
  exact KeyedProbe.trial_iff slots

theorem continued {h t : GeneratorMeta.World} {k : Key} {q : Probe}
    (slots : h.slots = []) (ok : Check h i k q t) : t.slots = [] := by
  obtain ⟨d,seen⟩ := ok
  exact (KeyedProbe.roles_kept seen).trans slots

theorem test_eq (a : Site) (c : Claim) : Query.eval (test a c) = KeyedInsert.test a c := by
  cases c with
  | own p q =>
    rw [test,KeyedProbe.discard,Query.bind,Query.run,store_effect,trial_eq,KeyedInsert.test]
    cases check start a.id (.string p) q <;> rfl
  | ordinary answer flags =>
    rw [test,Query.test,KeyedInsert.test]
    apply continue_eq;intro _
    rw [KeyedProbe.discard,Query.bind,Query.run,store_effect,trial_eq]
    cases check start a.proto a.property flags.probe <;> rfl
  | primordial name len flags =>
    rw [test,KeyedProbe.discard,Query.bind,Query.run,store_effect,store_then,trial_eq,KeyedInsert.test]
    cases check start a.proto a.property flags.probe with
    | none => rfl
    | some t =>
      dsimp only [Bind.bind,Option.bind]
      rw [store_then,trial_eq]
      cases check t a.id (key "name") (assertion flags name) with
      | none => rfl
      | some u =>
        dsimp only [Bind.bind,Option.bind]
        rw [trial_eq]
        cases check u a.id (key "length") (assertion flags len) <;> rfl

theorem tested_iff : Query.eval (test site c) = some () ↔ Tested site c := by
  rw [test_eq]
  refine ⟨tested,?_⟩
  intro ok
  have slots : start.slots = [] := rfl
  cases c with
  | own =>
    obtain ⟨t,ok⟩ := ok
    exact repack ((trial_iff slots).mpr ok) rfl
  | ordinary =>
    obtain ⟨eq,t,ok⟩ := ok
    exact repack (x := ()) (by rw [decide_eq_true eq];rfl) (repack ((trial_iff slots).mpr ok) rfl)
  | primordial =>
    obtain ⟨t,u,z,one,two,three⟩ := ok
    have next := continued slots one
    exact repack ((trial_iff slots).mpr one) (repack ((trial_iff next).mpr two)
      (repack ((trial_iff (continued next two)).mpr three) rfl))

def metadata (a : Site) (c : Claim) :=
  (locate a).bind fun _ => test a c

theorem metadata_iff : Query.eval (metadata site c) = some () ↔ Metadata site c := by
  rw [metadata,Query.then_iff,locate_iff,tested_iff,Metadata]
  exact ⟨fun ⟨⟨l,r⟩,v⟩ => ⟨l,r,rfl,v⟩,fun ⟨l,r,_,v⟩ => ⟨⟨l,r⟩,v⟩⟩

theorem metadata_eq (a : Site) (c : Claim) :
    Query.eval (metadata a c) = KeyedInsert.metadata a c := by
  rw [metadata,locate,Query.bind,Query.bind,KeyedTableComposition.expect_eq,KeyedInsert.metadata]
  cases KeyedTable.verifyRead realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto) with
  | none => rfl
  | some _ =>
    dsimp only [Bind.bind,Option.bind]
    rw [KeyedTableComposition.expect_eq]
    apply continue_eq;intro _
    exact test_eq ..

end JsProof.Test262.KeyedInsertComposition
