import Test262TemporalInstantBoundsCalls

/-!
One global var declaration and two abrupt then two successful evaluations. All four use the same binding, namespace and progressively extended heap. Unrelated global descriptors are unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)
open TemporalBuiltin (ValueSlot)
open TemporalInstantInput (Realm Live)
variable {S : Type} {r : Realm} {w t z : World S} {fn i j k : ObjectId} {n m : Int}
open TemporalInstantInput (Lookup lookup)
open TopLevel (Env)
variable {q : Program} {s : Side} {strict : Bool} {e : Env}

open TopLevel (varProperty)
def Setup (strict : Bool) (q : Program) (base : Env) (e : Env) :=
  let v := literal q.entry q.magnitude
  let k := key "limit"
  ∃ start,
    base.declare (.script strict) k .variable = some start ∧
    start.read (.script strict) k = some .undef ∧
    start.target.own k = some (varProperty .undef) ∧
    start.assign (.script strict) k v = some e ∧
    ReadLimit strict q e ∧ e.target.own k = some (varProperty v) ∧
    e.target.prototype = base.target.prototype ∧
    ∀ other, other ≠ k → e.target.own other = base.target.own other

def Executed (strict : Bool) (q : Program) (r : Realm) (fn : ObjectId)
    (base : Env) (w z : World S) :=
  ∃ e a b c, Setup strict q base e ∧
    Reject strict q .lower e r w a ∧ Reject strict q .upper e r a b ∧
    Accept strict q .lower e r fn b c ∧ Accept strict q .upper e r fn c z ∧
    w.extendsHeap z

def Verified (strict : Bool) (q : Program) :=
  Checked q ∧ ∀ (S : Type) (r : Realm) (fn : ObjectId) (base : Env) (w : World S),
    Ready r fn w → TopLevel.find (key "limit") base.locals = none →
    base.target.own (key "limit") = none → base.target.extensible = true →
    ∃ z, Executed strict q r fn base w z

theorem verified (ok : check q = true) (strict : Bool) : Verified strict q := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r fn base w live absent fresh writable
  obtain ⟨start,e,setup⟩ := TopLevel.script_shadow absent fresh writable strict
    (literal q.entry q.magnitude)
  have value : ReadLimit strict q e := setup.2.2.2.2.1
  obtain ⟨a,lo,wa⟩ := reject live value (h.both .lower)
  obtain ⟨b,hi,ab⟩ := reject (live.later wa) value (h.both .upper)
  have wb := World.append wa ab
  obtain ⟨c,minimal,bc⟩ := accept (live.later wb) value (h.both .lower)
  have wc := World.append wb bc
  obtain ⟨z,maximal,cz⟩ := accept (live.later wc) value (h.both .upper)
  exact ⟨z,e,a,b,c,⟨start,setup⟩,lo,hi,minimal,maximal,World.append wc cz⟩

theorem realized (h : Verified strict q) :
    ∃ z, Executed strict q Fixture.realm 14 ⟨{},[]⟩ Fixture.world z :=
  h.2 Unit _ _ _ _ Fixture.ready rfl rfl rfl

end JsProof.Test262.TemporalInstantBounds
