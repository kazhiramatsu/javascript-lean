import FlowClassRegExpBorrowInvoke
import FlowClassLineage

/-! Allocate the caught error after the method call. Resolve the
    constructor in that heap, then observe the prototype chain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open Values (Datum Text)
open StringScripts (World proto getter)
open StringScripts.StringFlow (Code V basic basic_effect object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves assign assign_effect assigned)
open RegExpCursor (Method)

def verify (i : ObjectId) (answer : Bool) : Code Unit :=
  (Flow.PrototypeGraph.contains i errorProto).bind fun result =>
    expectTrue (decide (result = answer))

theorem direct {t : World} {i}
    (hit : t.node i = some (proto errorProto)) :
    Lineage.contains t i errorProto = some true := by
  rw [Lineage.contains,hit]
  have bound := Heap.node_lt hit
  dsimp only [Option.bind_some,proto]
  cases size : t.nodes.length with
  | zero => rw [size] at bound; exact False.elim (Nat.not_lt_zero _ bound)
  | succ => rw [Prototypes.walk,ite_eq_left rfl]

theorem verify_iff {i answer t u}
    (hit : t.node i = some (proto errorProto)) :
    Runs machine (verify i answer) t () u ↔ answer = true ∧ u = t := by
  rw [Flow.Linear.runs_iff,verify,sequence,Flow.PrototypeGraph.contains_effect,direct hit]
  cases answer with
  | false =>
    exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | true =>
    change some ((),t) = some ((),u) ↔ _
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    rintro ⟨_,rfl⟩
    rfl

def observe (answer : Bool) : Code Unit :=
  (allocate (proto errorProto)).bind fun i =>
    (path RegExpBorrow.error).bind fun _ => verify i answer

theorem observe_iff {answer h u} :
    Runs machine (observe answer) h () u ↔ Caught h answer u ∧ answer = true := by
  have fresh := h.allocate_fresh (proto errorProto)
  have node := h.node_allocate (proto errorProto)
  rw [observe,Flow.Linear.joined]
  constructor
  · rintro ⟨i,t,eq,rest⟩
    change some (h.allocate (proto errorProto)) = some (i,t) at eq
    have made := Option.some.inj eq
    rw [made] at node fresh
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨resolved,rfl⟩ := (path_effect _ _).run.mp first
    obtain ⟨same,rfl⟩ := (verify_iff node).mp last
    exact ⟨⟨i,made,fresh,node,resolves.mp resolved,
      ⟨fun _ => .edge node rfl,fun _ => same⟩⟩,same⟩
  rintro ⟨⟨i,made,_,seen,ok,_⟩,same⟩
  exact ⟨i,u,congrArg some made,.bind ((path_effect _ _).run.mpr ⟨resolves.mpr ok,rfl⟩)
    ((verify_iff seen).mpr ⟨same,rfl⟩)⟩

end JsProof.Test262.RegExpBorrow.BorrowFlow
