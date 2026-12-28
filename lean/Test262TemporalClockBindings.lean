import Test262TemporalClockRealm

/-!
The three global var declarations are processed before evaluation.
The numeric assignments and reads occur in source order. The value
bound to seconds is the binary64 conversion of the BigInt quotient.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalClock
open Objects Objects.Temporal Objects.Temporal.Now
open Values (Number Text)
open GeneratorMeta (V key str ascii)

open TopLevel (Env)
def num (z : Int) : V := .primitive (.number (.ofInt z))
def dateValue (x : Now.Reading) := num (millis x.ns)
def result (x : Now.Reading) := num (quotient x.ns)
def first := key "nowBefore"
def middle := key "seconds"
def last := key "nowAfter"

def Variables (s : Bool) (q : Readings) :=
  let g := TopLevel.Goal.script s
  ∃ a b c d e f : Env,
    (Env.mk {} []).declare g first .variable = some a ∧
    a.declare g middle .variable = some b ∧ b.declare g last .variable = some c ∧
    c.read g first = some .undef ∧ c.read g middle = some .undef ∧ c.read g last = some .undef ∧
    c.assign g first (dateValue q.before) = some d ∧
    d.assign g middle (result q.sample) = some e ∧
    e.assign g last (dateValue q.after) = some f ∧
    f.read g middle = some (result q.sample) ∧ f.read g first = some (dateValue q.before) ∧
    f.read g last = some (dateValue q.after)

theorem variables (s : Bool) (q : Readings) : Variables s q := by
  let start : Object := {}
  let a := start.put first (TopLevel.varProperty .undef)
  let b := a.put middle (TopLevel.varProperty .undef)
  let c := b.put last (TopLevel.varProperty .undef)
  let d := c.put first (TopLevel.varProperty (dateValue q.before))
  let e := d.put middle (TopLevel.varProperty (result q.sample))
  let f := e.put last (TopLevel.varProperty (dateValue q.after))
  exact ⟨⟨a,[]⟩,⟨b,[]⟩,⟨c,[]⟩,⟨d,[]⟩,⟨e,[]⟩,⟨f,[]⟩,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

def DateRead (m : Methods) {S : Type} (w : World S) (reading : Now.Reading) :=
  IntrinsicOwn.Reads w.heap m.date (key "now") (.object m.dateNow) ∧
  Exact (millis reading.ns)

def Evaluated (s : Bool) (q : Readings) (r : TemporalNow.Realm) (m : Methods)
    {S : Type} (w t : World S) (i : ObjectId) :=
  DateRead m w q.before ∧
  TemporalNow.Called s r .instant q.sample [] w i t ∧
  Extracted m t i q.sample.ns ∧
  BinaryScript.Big.run .div q.sample.ns 1000000 = some (.ok (quotient q.sample.ns)) ∧
  Exact (quotient q.sample.ns) ∧ DateRead m t q.after ∧ Variables s q ∧
  (outcome q = .pass ↔ enclosed q.before.ns q.sample.ns q.after.ns) ∧ w.extendsHeap t

theorem evaluate {S : Type} {r : TemporalNow.Realm} {m : Methods} {w : World S}
    (live : Live r m w) (s : Bool) (q : Readings) :
    ∃ i t, Evaluated s q r m w t i := by
  obtain ⟨i,t,created⟩ := allocate w r.proto .instant q.sample
  have ext := created.2.2.2.2.2.2.2
  have after := live.later ext
  exact ⟨i,t,⟨live.date.read,(exactValues _).1⟩,TemporalNow.called s live.temporal created [] (.inl rfl),
    extract after created,(exactValues _).2.2,(exactValues _).2.1,
    ⟨after.date.read,(exactValues _).1⟩,variables s q,pass_iff q,ext⟩

end JsProof.Test262.TemporalClock
