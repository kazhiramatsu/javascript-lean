import Test262TemporalSubclassRead

/-!
TemporalHelpers.checkSubclassingIgnored and its static counterpart.
The proof quantifies over live realms with arbitrary initial heaps.
The finite source harness is expanded into all its ordered trials.
No engine outcome is an input to the computation or callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)

structure Verified (s : Bool) (p : Program) (b : Option Payload) (y : ResultValue) : Prop where
  computed : Computed p b y
  member : ∀ c ∈ trials p.request, c.static = !p.request.init.isSome
  counted : ∀ c ∈ trials p.request, ∀ r (w : World Nat), w.heap.extra = c.count →
    Live r p.request w → Counted s r p c b y w
  all : ∀ (S : Type) r (w : World S), Live r p.request w →
    ∃ t ids, Runs s r p b y (trials p.request) w t ids ∧
      ids.length = (trials p.request).length ∧ ids.Nodup ∧ t.heap.extra = w.heap.extra ∧
      (∀ i ∈ ids, w.heap.node i = none ∧
        t.heap.node i = some {prototype := some r.parent} ∧ t.internal i = some y.payload)
  witness : ∃ t ids, Live Fixture.realm p.request (Fixture.world p.request) ∧
    Runs s Fixture.realm p b y (trials p.request) (Fixture.world p.request) t ids

theorem verified {p ts} (shape : parse ts = some p) (ok : check p = true) (s : Bool) :
    ∃ b y, Verified s p b y := by
  obtain ⟨b,y,good⟩ := computed ok
  have sep := separate shape
  have live := Fixture.live p.request sep.1
  obtain ⟨u,is,done⟩ := run s good sep (trials p.request) live
  refine ⟨b,y,good,fun _ mem => kind mem,?_,?_,u,is,live,done⟩
  · intro c _ r w before ready
    exact counted s c good sep w before ready
  · intro S r w ready
    obtain ⟨t,ids,proof⟩ := run s good sep (trials p.request) ready
    exact ⟨t,ids,proof,proof.frame.2,proof.distinct,proof.frame.1.1,proof.results⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p b y, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p b y

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨b,y,h⟩ := verified parsed ok strict
  exact ⟨ts,p,b,y,lexedWith _ bind comment tokens strict,parsed,h⟩

end JsProof.Test262.TemporalSubclass
