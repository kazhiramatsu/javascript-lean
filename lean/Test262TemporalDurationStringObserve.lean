import Test262TemporalDurationStringRealm

/-!
The epoch assertion reads an inherited accessor with the newly
allocated result as the receiver. Its brand is checked before the
internal slot is projected. Temporal helper assertions use the existing
field and precision contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

def epoch (x : Payload) : Option Int :=
  match x with
  | .instant n | .zonedUTC n => some n
  | _ => none

def getter (w : World S) (i : ObjectId) (_ : List V) (h : Heap S) :
    Option (Outcome S V) := do
  let x ← w.internal i
  return (.normal (.primitive (.big (← epoch x))),h)

structure Epoch (w : World S) (f : Family) (i : ObjectId) (n : Int) : Prop where
  reported : TemporalGetter.registered "epochNanoseconds" (TemporalAPI.getters f.name) = true
  access : ∃ g, ∀ call : Calls S,
    call g (.object i) [] w.heap = (.normal (.primitive (.big n)),w.heap) →
    Get call w.heap i (key "epochNanoseconds") (.object i) 2 (.normal (.primitive (.big n)),w.heap)
  value : enter w.slots (.require f) (.object i) [] w.heap (getter w) =
    some (.normal (.primitive (.big n)),w.heap)

theorem read_epoch {n} (ambient : Ambient r s w) (state : Stored r w i y)
    (same : y.family = s.family) (ok : epoch y = some n) : Epoch w s.family i n := by
  have family : epochFamily s.family := by
    rw [← same]
    cases y <;> first | cases ok | skip
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨g,_,obj,h,own⟩ := ambient.getter family
  refine ⟨?_,⟨g,?_⟩,?_⟩
  · unfold epochFamily at family
    rcases family with eq | eq <;> rw [eq] <;> decide
  · intro call hit
    rw [← same] at h
    refine ⟨_,Search.parent state.node rfl rfl (.own h own),?_⟩
    rw [← hit]
    exact Objects.Read.getter
  · rw [← same,accepted state.ready.branded,getter,state.slot]
    change (do pure (.normal (.primitive (.big (← epoch y))),w.heap) : Option (Outcome S V)) = _
    rw [ok]
    rfl

inductive Observed (r : Realm) (s : Site) (w : World S) : Result → V → Expect → Prop where
  | fields {v a h xs} : Stored r w a v → TemporalHelpers.Matches v h xs →
      Observed r s w (.object v) (.object a) (.fields h xs)
  | nanos {v a n} : Stored r w a v → Epoch w s.family a n →
      Observed r s w (.object v) (.object a) (.epoch n)
  | zero : Observed r s w .zero (.primitive (.number .posZero)) .zero

inductive Output (r : Realm) (s : Site) (w : World S) : Result → V → Prop where
  | object {v a} : Stored r w a v → v.family = s.family → Output r s w (.object v) (.object a)
  | zero : Output r s w .zero (.primitive (.number .posZero))

theorem observed {v expected} (ambient : Ambient r s w) (made : Output r s w out v)
    (ok : agree out expected = true) : Observed r s w out v expected := by
  cases made with
  | zero => cases expected <;> first | exact .zero | cases ok
  | @object x a state same =>
    cases expected with
    | zero => cases ok
    | fields h xs => exact .fields state (TemporalHelpers.matches_check ok)
    | epoch n =>
      refine .nanos state (read_epoch ambient state same ?_)
      cases x <;> simp only [agree,decide_eq_true_eq] at ok <;> cases ok <;> rfl

end JsProof.Test262.TemporalDurationString
