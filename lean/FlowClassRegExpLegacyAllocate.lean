import FlowClassRegExpLegacyRecord

/-! Literal creation is a scoped operation. The local flag table
    travels alongside the returned identity. Only the heap escapes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

open StringFlags (Realm)
open RegExpCore (AnswerId)
variable {r : Row} {i : ObjectId} {a : AnswerId}

def fresh (r : Row) : Code (ObjectId × Realm) :=
  .read fun f => (Flow.Linear.isolate ⟨f.heap,{}⟩ (allocate r.pattern.flags)).bind fun q =>
    .write {f with heap := q.2.heap} (.done q)

theorem fresh_effect (r : Row) (x : Frame) :
    effect (fresh r) x = some (r.fresh x.heap,⟨x.prior,(r.fresh x.heap).2.heap⟩) := by
  rw [fresh,effect,sequence,Flow.Linear.isolate_eq,allocate_effect]
  rfl

theorem fresh_iff {q} :
    Runs machine (fresh r) x q y ↔ q = r.fresh x.heap ∧ y = ⟨x.prior,q.2.heap⟩ := by
  rw [Flow.Linear.runs_iff,fresh_effect]
  exact ⟨fun ok => by cases ok; exact ⟨rfl,rfl⟩,fun ⟨eq,endAt⟩ => by cases eq;cases endAt;rfl⟩

def invokeAt (r : Row) (i : ObjectId) : Code AnswerId :=
  (heap.embed (RegExpContext.ContextFlow.run r.pattern.rule i r.call.method r.call.input)).bind fun
    | .normal result => .done result
    | _ => .blocked "unexpected abrupt matcher execution"

theorem normal_iff : Runs machine (invokeAt r i) x a y ↔
    Invoked r.pattern.rule i r.call.method r.call.input x.heap (.normal a,y.heap) ∧
      y.prior = x.prior := by
  rw [invokeAt,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,exec,done⟩
    obtain ⟨w,hit,rfl⟩ := heap.frame.mp exec
    cases out <;> cases done
    exact ⟨run_iff.mp hit,rfl⟩
  rintro ⟨ok,prior⟩
  exact ⟨.normal a,_,heap.frame.mpr ⟨y.heap,run_iff.mpr ok,rfl⟩,
    Runs.done_iff.mpr ⟨rfl,by cases y; dsimp only at prior; rw [prior];rfl⟩⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
