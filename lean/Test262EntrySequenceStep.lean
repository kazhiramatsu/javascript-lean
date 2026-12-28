import Test262EntrySequenceRealm

/-! A successful iterator call selects its arm at the old counter,
increments once, runs the optional write, and then builds its pair.
The body reaches the done arm without another increment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Objects

def atCounter : List Branch → Nat → Option Branch
  | [],_ => none
  | first::_,0 => some first
  | _::rest,n+1 => atCounter rest n

def inc (h : Store) : Store :=
  {h with extra := {h.extra with counter := h.extra.counter+1}}

def update (h : Store) (arm : Branch) :=
  if arm.replace then replace (inc h) else some (inc h)

def choose (h : Store) (arm : Branch) : Option Reply := do
  guard (decide (h.extra.counter < 9007199254740991))
  let u ← update h arm
  let t ← item u arm.entry
  return finish t (some u.nodes.length)

def advance (arms : List Branch) (h : Store) : Reply :=
  let t := log h (.tick h.extra.counter)
  match atCounter arms h.extra.counter with
  | none => finish t none
  | some arm => (choose t arm).getD (unsupported t)

theorem at_end (arms : List Branch) : atCounter arms arms.length = none := by
  induction arms with
  | nil => rfl
  | cons a tail ih => exact ih

theorem exhausted {h : Store} {arms : List Branch} (eq : h.extra.counter = arms.length) :
    advance arms h = finish (log h (.tick h.extra.counter)) none := by
  rw [advance,eq,at_end]

theorem chosen (ok : choose h arm = some reply) :
    h.extra.counter < 9007199254740991 ∧
    ∃ u t, (if arm.replace then replace (inc h) else some (inc h)) = some u ∧
      item u arm.entry = some t ∧ reply = finish t (some u.nodes.length) := by
  obtain ⟨bound,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨u,update,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨t,allocated,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact ⟨of_decide_eq_true bound,u,t,update,allocated,rfl⟩

def first (h : Store) (closure : Closure) : Reply :=
  let key := empty.put toStringKey (.fresh (.object (h.nodes.length + 1)))
  let t := ((h.allocate key).2.allocate empty).2
  (.normal (.object h.nodes.length),
    log {t with extra := {t.extra with key := some h.nodes.length}} (.first closure.label))

def second (r : Recording) (h : Store) (closure : Closure) : Reply :=
  let value := closure.label ++ r.valueSuffix
  if value.length ≤ 9007199254740991 then
    (.normal (string value),log h (.second closure.label))
  else unsupported h

def converted (r : Recording) (h : Store) (closure : Closure) : Reply :=
  let name := closure.label ++ r.keySuffix
  if name.length ≤ 9007199254740991 then
    (.normal (string name),log h (.toKey closure.label))
  else unsupported h

theorem first_event (h : Store) (closure : Closure) :
    (first h closure).2.extra.events = h.extra.events ++ [.first closure.label] := rfl

theorem second_event (r : Recording) (h : Store) (closure : Closure)
    (fits : (closure.label ++ r.valueSuffix).length ≤ 9007199254740991) :
    (second r h closure).2.extra.events = h.extra.events ++ [.second closure.label] := by
  rw [second,ite_eq_left fits];rfl

theorem convert_event (r : Recording) (h : Store) (closure : Closure)
    (fits : (closure.label ++ r.keySuffix).length ≤ 9007199254740991) :
    (converted r h closure).2.extra.events = h.extra.events ++ [.toKey closure.label] := by
  rw [converted,ite_eq_left fits];rfl

end JsProof.Test262.EntrySequence
