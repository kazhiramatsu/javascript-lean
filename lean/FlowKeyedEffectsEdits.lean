import FlowKeyedCombineSpread
import FlowLinearChange
import FlowLinearFrame
import Test262KeyedEffects

/-!
Each user callback edits the current table and log in order. Each
table update implements the ordinary Set store or delete judgment.
A branch can continue with the newly edited table or return directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


abbrev Plan := Code Effects

def edit (e : Edit) : Plan Unit :=
  match e with
  | .log label => modify fun s => s.log label
  | .insert d => modify fun s =>
    {s with live := Keyed.Combine.insertKey (.primitive d) s.live}
  | .erase d => modify fun s =>
    {s with live := Keyed.erase (Keyed.canonical (.primitive d)) s.live}

theorem edit_eq (e : Edit) (s : Effects) : store (edit e) s = some (applyEdit s e) := by
  cases e <;> rfl

theorem edited : Trace (edit e) s () t ↔ Performed s t e := by
  rw [Trace,store_trace,edit_eq,Option.some.injEq,apply_iff]

def edits (es : List Edit) := KeyedSchedule.schedule edit es

theorem edits_eq (es : List Edit) (s : Effects) : store (edits es) s = some (applyAll s es) :=
  KeyedSchedule.execute_eq (fun s e => some (applyEdit s e)) (fun s es => some (applyAll s es))
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s e => edit_eq e s)

theorem edits_iff : Trace (edits es) s () t ↔ PerformedAll s es t := by
  rw [Trace,store_trace,edits_eq,Option.some.injEq,KeyedEffects.edits_iff]

theorem edits_append : Trace (edits (es ++ more)) s () t ↔
    ∃ u, Trace (edits es) s () u ∧ Trace (edits more) u () t := KeyedSchedule.append

def finish (v : V) (reply : Reply) : Plan Bool := fetch (result v reply) .done

theorem finish_eq (v : V) (reply : Reply) (s : Effects) :
    effect (finish v reply) s = finishHas s v reply := by
  rw [finish,Flow.Linear.lookup,finishHas];rfl

def branches (v : V) (fallback : Reply) : List Arm → Plan Bool
  | [] => finish v fallback
  | a::rest =>
    if ObjectBox.strict v (.primitive a.matchValue) then
      (edits a.effects).bind fun _ =>
      match a.stop with
      | none => branches v fallback rest
      | some answer => finish v answer
    else branches v fallback rest

theorem branches_eq (v : V) (fallback : Reply) (arms : List Arm) (s : Effects) :
    effect (branches v fallback arms) s = branch v fallback s arms := by
  induction arms generalizing s with
  | nil => exact finish_eq ..
  | cons a rest ih =>
    rw [branches,branch]
    split
    · rw [resume,edits_eq]
      cases a.stop with
      | none => exact ih _
      | some => exact finish_eq ..
    · exact ih s

def testHas (f : Has) (v : V) : Plan Bool :=
  (edits f.before).bind fun _ => branches v f.fallback f.arms

theorem has_eq (f : Has) (v : V) (s : Effects) :
    effect (testHas f v) s = has f s v := by
  rw [testHas,resume,edits_eq];exact branches_eq ..

end JsProof.Test262.KeyedEffectsComposition
