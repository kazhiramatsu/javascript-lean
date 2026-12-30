import Test262TemporalSpanSeriesArgument

/-!
Each invoked method receives the original primitive or object argument.
The options and ToTemporal copies precede the derivation and allocation
of a fresh duration. Lookup is justified on the receiver's prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {S : Type} {w v t z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict : Bool} {q : Query}

open TemporalDelta (site)
open TemporalPrecision (Setup prepare)

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point)
    (i : ObjectId) (loc : Env ObjectId) (arg : Operand) (x : V) (q : Query)
    (w z : World S) : Prop where
  held : Held r w a i
  resolved : Resolved strict w.heap r.root r.fn (site a q.since).target
  callable : r.calls r.fn = true
  lookup : TemporalInvalid.MemberLookup r (site a q.since) w i
  supplied : ValueOf r w loc arg x b
  invoke : ∃ opt t u v s d result,
    Setup r fn q.bag w b opt t u v ∧
    TemporalInvalid.Enters (site a q.since) t i (arguments x opt q.bag) ∧
    t.internal i = some a.payload ∧ ValueOf r t loc arg x b ∧
    ReadOptions v opt q.bag a.payload.family s ∧
    Created r v ⟨.duration d,0⟩ result z ∧ z.internal result = some (.duration d) ∧
    Correct q a b d s

theorem call {loc arg x} (strict : Bool) (live : Live r (site a q.since) w)
    (clean : Pristine r fn w) (held : Held r w a i) (value : ValueOf r w loc arg x b)
    (valid : b.payload.valid = true) (ok : test q a b = true) :
    ∃ z, Call strict r fn a b i loc arg x q w z ∧ w.extendsHeap z := by
  obtain ⟨d,s,good⟩ := correct ok
  have member : (site a q.since).op.proto = true := by
    cases h : q.since <;> rfl
  have found := TemporalInvalid.Ready.method (s := site a q.since) held.ready live member
  obtain ⟨id,t,u,v,setup⟩ := prepare r fn q.bag w valid
  have entry := held.more setup.before
  have enter := TemporalInvalid.enters (s := site a q.since) entry.ready
    (arguments x id q.bag)
  have wv := World.append setup.before setup.after
  have reads := read_options (clean.more wv) setup.options good.settings
  obtain ⟨k,z,created,result,vz⟩ :=
    TemporalRound.create r v (p := ⟨.duration d,0⟩) good.semantics.valid
  exact ⟨_,⟨held,live.resolved strict,live.callable,found,value,id,t,u,v,s,d,k,
    setup,enter,entry.slot,value.kept setup.before,reads,created,result.slot,good⟩,
    World.append wv vz⟩

end JsProof.Test262.TemporalSpanSeries
