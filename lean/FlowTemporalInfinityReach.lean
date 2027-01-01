import FlowTemporalInfinityProbe
import FlowTemporalInfinityPrior
import FlowTemporalInfinityFetch
import FlowTemporalInfinityEnter

/-!
Factor a trial at the successful numeric property read. The sampled
object, the value inserted in the record, and the value actually read
must be identical. Keep provenance of all the intermediate states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalInvalidComposition (test_step)

structure Reached (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text)
    (a : Trial) (w u z y : World S) (v : V) (b : ObjectId) (more : List V) : Prop where
  probe : Probe r sym k sign w a.observed v u
  resolves : TemporalBuiltin.Resolved strict u.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  member : p.site.op.proto = true → TemporalInvalid.MemberLookup r p.site u i
  evaluates : Argument r p j k v u opt b more z
  enters : p.site.op.proto = true → TemporalInvalid.Enters p.site z i (arguments p i b a more)
  first : Prior r p i a z y
  reads : Fetch y b p.values k v p.order

def reach (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId) (p : TemporalInfinity.Program)
    (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text) (a : Trial) : Code S V :=
  (sample r sym k sign a.observed).bind fun sampled =>
  seq (resolve strict r p i) <|
  (makeArgument r p j k sampled opt).bind fun pair =>
    seq (enter p i pair.1 a pair.2) <|
    seq (before r p i a) <|
    (fetchField pair.1 p.values k p.order).bind fun read =>
      seq (ensure (decide (read = sampled))) (.done read)

theorem reach_iff : Runs sys (reach strict r sym p i j k sign opt a) w v y ↔
    ∃ u z b more, Reached strict r sym p i j k sign opt a w u z y v b more := by
  rw [reach,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,next⟩
    obtain ⟨found,fn,member,rest⟩ := resolve_step.mp next
    obtain ⟨⟨_,_⟩,_,args,step⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,gate,later⟩ := seq_iff.mp step
    obtain ⟨entered,rfl⟩ := enter_iff.mp gate
    obtain ⟨_,first,last⟩ := seq_iff.mp later
    obtain ⟨_,_,got,eq⟩ := Runs.bind_iff.mp last
    obtain ⟨read,rfl⟩ := fetch_iff.mp got
    obtain ⟨same,done⟩ := test_step.mp eq
    cases done
    cases of_decide_eq_true same
    exact ⟨_,_,_,_,sample_iff.mp init,found,fn,member,argument_iff.mp args,entered,before_iff.mp first,read⟩
  · rintro ⟨u,z,b,more,h⟩
    refine ⟨v,u,sample_iff.mpr h.probe,resolve_step.mpr ⟨h.resolves,h.callable,h.member,?_⟩⟩
    refine Runs.bind (argument_iff.mpr h.evaluates) ?_
    exact seq_iff.mpr ⟨z,enter_iff.mpr ⟨h.enters,rfl⟩,seq_iff.mpr ⟨y,before_iff.mpr h.first,
      Runs.bind (fetch_iff.mpr ⟨h.reads,rfl⟩) (test_step.mpr ⟨decide_eq_true rfl,.done⟩)⟩⟩

theorem reached_state (h : Reached strict r sym p i j k sign opt a w u z y v b more) :
    u.extendsHeap y ∧ w.extendsHeap y ∧ y.symbol = w.symbol := by
  obtain ⟨wu,sw⟩ := sample_state h.probe
  obtain ⟨uz,su⟩ := argument_state h.evaluates
  obtain ⟨zy,sz⟩ := before_state h.first
  have uy := World.append uz zy
  exact ⟨uy,World.append wu uy,sz.trans (su.trans sw)⟩

end JsProof.Test262.TemporalInfinityComposition
