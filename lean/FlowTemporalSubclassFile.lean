import FlowTemporalSubclassRun

/-!
Source-level equivalence for both strictness modes. Retain the distinct
counter experiment per trial, the universal ambient-realm quantifier and a
concrete fixture. The shape proof needs no additional host assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

structure File (strict : Bool) (p : TemporalSubclass.Program)
    (b : Option Payload) (y : ResultValue) : Prop where
  member : ∀ c ∈ trials p.request, c.static = !p.request.init.isSome
  counted : ∀ c ∈ trials p.request, ∀ r (w : World Nat), w.heap.extra = c.count →
    Live r p.request w → CountedTrial strict r p b c w
  all : ∀ (S : Type) r (w : World S), Live r p.request w →
    ∃ t ids, Executes strict r p w b y ids t
  witness : ∃ t ids, Live Fixture.realm p.request (Fixture.world p.request) ∧
    Executes strict Fixture.realm p (Fixture.world p.request) b y ids t

theorem file_iff :
    File strict p b y ↔ Verified strict p b y := by
  constructor
  · intro h
    obtain ⟨u,js,ready,trial⟩ := h.witness
    obtain ⟨good,exampleRun⟩ := execution_iff.mp trial
    refine ⟨good,h.member,?_,?_,u,js,ready,exampleRun⟩
    · intro c mem r w initial live
      exact (counted_iff good).mp (h.counted c mem r w initial live)
    · intro S r w live
      obtain ⟨t,ids,vm⟩ := h.all S r w live
      have old := (execution_iff.mp vm).2
      exact ⟨t,ids,old,old.frame.2,old.distinct,old.frame.1.1,old.results⟩
  · intro h
    obtain ⟨u,js,ready,exampleRun⟩ := h.witness
    refine ⟨h.member,?_,?_,u,js,ready,execution_iff.mpr ⟨h.computed,exampleRun⟩⟩
    · intro c mem r w initial live
      exact (counted_iff h.computed).mpr (h.counted c mem r w initial live)
    · intro S r w live
      obtain ⟨t,ids,old,_⟩ := h.all S r w live
      exact ⟨t,ids,execution_iff.mpr ⟨h.computed,old⟩⟩

theorem actual (file : File strict p b y) (live : Live r p.request w) :
    ∃ t ids, Executes strict r p w b y ids t ∧ ids.Nodup ∧
      ids = addresses b w.heap.nodes.length (trials p.request) ∧ t.heap.extra = w.heap.extra ∧
      (∀ i ∈ ids, w.heap.node i = none ∧
        t.heap.node i = some {prototype := some r.parent} ∧ t.internal i = some y.payload) := by
  obtain ⟨t,ids,vm⟩ := file.all _ r w live
  obtain ⟨good,run⟩ := execution_iff.mp vm
  have series := (series_iff good).mpr run
  exact ⟨t,ids,vm,run.distinct,(sizes series good).1,run.frame.1.1,run.results⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p b y, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p b y

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalSubclass.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' file_iff)

theorem pass {src header body : String} {ts : TemporalSubclass.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨b,y,h⟩ := verified parsed ok strict
  exact ⟨ts,p,b,y,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr h⟩

end JsProof.Test262.TemporalSubclassComposition
