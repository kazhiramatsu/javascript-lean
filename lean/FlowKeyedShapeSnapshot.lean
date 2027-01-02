import FlowKeyedProbeSeries
import FlowClassLinearClosed
import FlowIntrinsicSnapshot
import Test262KeyedShape

/-!
Materialize the complete own descriptor in a private heap. Reuse
the same snapshot as the intrinsic property model. The getter and
setter fields are read on the fresh object without invoking either.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


variable {A B : Type} {op : Query.Op A} {step : A → Query.Op B} {result : B}

theorem bind_iff :
    Query.eval (op.bind step) = some result ↔
      ∃ v, Query.eval op = some v ∧ Query.eval (step v) = some result := by
  rw [Query.bind]
  exact ⟨GeneratorMeta.unpack,fun ⟨_,l,r⟩ => repack l r⟩

def materialize (h : World) (s : Site) : Query.Op (ObjectId × World) :=
  isolate h (closed (IntrinsicPlans.snapshot s.owner objectProto s.key))

theorem materialized : Query.eval (materialize h s) = some (i,t) ↔
    IntrinsicOwn.getOwnDescriptor h s.owner objectProto s.key = some (.normal (.object i),t) := by
  rw [materialize,Query.run,← runs_iff,closed_iff (sys := IntrinsicPlans.system),
    IntrinsicPlans.snapshot_iff]

def inspect (h : World) (s : Site) : Query.Op Pair :=
  insist (!s.brand.weak) <|
  fetch (h.node s.owner) fun o =>
  insist (decide (o.own s.key = some s.d)) <|
  (materialize h s).bind fun (i,t) =>
  (expect t i (key "get") (.object s.fn)).bind fun _ =>
  (expect t i (key "set") .undef).bind fun _ => .done ⟨i,t⟩

theorem inspect_iff : Query.eval (inspect h s) = some p ↔ DescriptorOf h s p := by
  rw [inspect,Query.test]
  constructor
  · intro ok
    obtain ⟨_,kind,more⟩ := GeneratorMeta.unpack ok
    rw [Query.lookup] at more
    obtain ⟨o,node,more⟩ := GeneratorMeta.unpack more
    rw [Query.test] at more
    obtain ⟨_,own,more⟩ := GeneratorMeta.unpack more
    obtain ⟨⟨i,t⟩,made,rest⟩ := bind_iff.mp more
    obtain ⟨⟨⟩,get,rest⟩ := bind_iff.mp rest
    obtain ⟨⟨⟩,set,done⟩ := bind_iff.mp rest
    cases done
    have field := of_decide_eq_true (GeneratorMeta.guarded own)
    have run := materialized.mp made
    obtain ⟨j,u,hit,fresh⟩ := IntrinsicOwn.returned node field objectProto
    cases Option.some.inj (run.symm.trans hit)
    exact ⟨(Bool.not_eq_true' _).mp (GeneratorMeta.guarded kind),⟨_,node,field⟩,run,fresh,
      KeyedProbe.expect_iff.mp get,KeyedProbe.expect_iff.mp set⟩
  · intro ok
    obtain ⟨o,node,own⟩ := ok.own
    refine repack (x := ()) (by rw [ok.strong];rfl) ?_
    rw [Query.lookup]
    refine repack node ?_
    rw [Query.test]
    refine repack (x := ()) (by rw [decide_eq_true own];rfl) ?_
    exact bind_iff.mpr ⟨_,materialized.mpr ok.ran,
      bind_iff.mpr ⟨_,KeyedProbe.expect_iff.mpr ok.get,
        bind_iff.mpr ⟨_,KeyedProbe.expect_iff.mpr ok.set,rfl⟩⟩⟩

theorem inspect_complete (ok : DescriptorOf h s p) : KeyedShape.inspect h s = some p := by
  obtain ⟨o,node,own⟩ := ok.own
  exact repack (x := ()) (by rw [ok.strong];rfl) (repack node
    (repack (x := ()) (by rw [decide_eq_true own];rfl) (repack ok.ran
      (repack (KeyedTable.verify_iff.mpr ok.get)
        (repack (KeyedTable.verify_iff.mpr ok.set) rfl)))))

def verify (h : World) (i : ObjectId) (k : Key) (q : Probe) :=
  KeyedProbe.discard (graph h) (GeneratorMetaComposition.probe i k q)

theorem verify_iff : Query.eval (verify h i k q) = some () ↔ Verified h i k q := by
  rw [verify,KeyedProbe.discard_iff,Verified]
  exact exists_congr fun _ => exists_congr fun _ =>
    KeyedProbe.probe_iff (KeyedProbe.ordinary rfl i)

theorem verify_complete (ok : Verified h i k q) : KeyedShape.verify h i k q = some () := by
  obtain ⟨d,u,seen⟩ := ok
  have ran := KeyedProbe.probe_complete (KeyedProbe.ordinary (h := graph h) rfl i) seen
  rw [Trace,trace_iff,GeneratorMetaComposition.probe_eq] at ran
  exact repack ran rfl

end JsProof.Test262.KeyedShapeComposition
