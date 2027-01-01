import FlowTemporalSubclassSeries

/-!
Compute the fresh addresses and both allocation counters directly from the
initial heap. Each trial consumes two symbols, three scaffolding objects,
two optional receiver objects and exactly one intrinsic result.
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

def setupCount : Option Payload → Nat
  | none => 3
  | some _ => 5

def addresses (b : Option Payload) (n : Nat) : List Trial → List ObjectId
  | [] => []
  | _::cs => (n + setupCount b) :: addresses b (n + (setupCount b + 1)) cs

private theorem pushed {o : Object} :
    (w.push o b).heap.nodes.length = w.heap.nodes.length + 1 := by
  change (w.heap.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

theorem entry_size (entry : Entered w r p c b z self) :
    z.heap.nodes.length = w.heap.nodes.length + setupCount b ∧ z.symbol = w.symbol + 2 := by
  have eq := entry.endState
  cases b with
  | none =>
    cases eq
    refine ⟨?_,rfl⟩
    rw [scaffold,pushed,pushed,pushed]
    rfl
  | some x =>
    cases eq
    refine ⟨?_,rfl⟩
    rw [install,pushed,decorate,pushed,scaffold,pushed,pushed,pushed]
    rfl

theorem return_size (out : Returned strict r p c y z self i t) :
    i = z.heap.nodes.length ∧ t.heap.nodes.length = z.heap.nodes.length + 1 ∧ t.symbol = z.symbol := by
  have hit := out.result.creates
  rw [create,World.create,ite_eq_left out.result.createdObject.1] at hit
  cases hit
  exact ⟨rfl,by simp only [World.push,Heap.allocate,List.length_append,List.length_singleton],rfl⟩

theorem step_size (h : Step strict r p b c w i t) (good : Computed p b y) :
    i = w.heap.nodes.length + setupCount b ∧
    t.heap.nodes.length = w.heap.nodes.length + (setupCount b + 1) ∧
    t.symbol = w.symbol + 2 := by
  obtain ⟨_,_,entry,out⟩ := (step_iff good).mp h
  obtain ⟨id,size,symbol⟩ := return_size out
  exact ⟨id.trans (entry_size entry).1,by rw [size,(entry_size entry).1,Nat.add_assoc],
    symbol.trans (entry_size entry).2⟩

theorem sizes (h : Series strict r p b cs w ids t) (good : Computed p b y) :
    ids = addresses b w.heap.nodes.length cs ∧
    t.heap.nodes.length = w.heap.nodes.length + cs.length * (setupCount b + 1) ∧
    t.symbol = w.symbol + cs.length * 2 := by
  induction cs generalizing w ids with
  | nil =>
    obtain ⟨rfl,rfl⟩ := nil_iff.mp h
    simp only [addresses,List.length_nil,Nat.zero_mul,Nat.add_zero,and_self]
  | cons c cs ih =>
    obtain ⟨_,_,_,step,tail,rfl⟩ := cons_iff.mp h
    obtain ⟨id,one,sym⟩ := step_size step good
    obtain ⟨list,size,last⟩ := ih tail
    refine ⟨?_,?_,?_⟩
    · rw [addresses,id,list,one]
    · rw [size,one,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm (_ * _)]
    · rw [last,sym,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm (_ * _)]

theorem results (h : Series strict r p b cs w ids t) (good : Computed p b y) :
    w.extendsHeap t ∧ t.heap.extra = w.heap.extra ∧ ids.length = cs.length ∧ ids.Nodup ∧
      ∀ i ∈ ids, w.heap.node i = none ∧
        t.heap.node i = some {prototype := some r.parent} ∧ t.internal i = some y.payload := by
  have run := (series_iff good).mp h
  exact ⟨run.frame.1,run.frame.1.1,run.frame.2,run.distinct,run.results⟩

end JsProof.Test262.TemporalSubclassComposition
