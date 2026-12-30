import Test262StringPointApplyInvoke

/-! The comma expression allocates a closure, then reads TypeError.
It never executes the left operand's body. Only assert.throws invokes
a callback. Fresh callback and prototype objects are retained but no
operation can escape either reference or observe its source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPointApply
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)

def closureObject (p : ObjectId) :=
  StringScripts.proto 34 [
    GeneratorMeta.hidden "length" (GeneratorMeta.num 0), GeneratorMeta.link p true]

def protoObject (i : ObjectId) :=
  StringScripts.proto 0 [(key "constructor",BoxedBrand.link i)]

def allocate (h : World) : World :=
  let (i,t) := h.allocate (closureObject (h.nodes.length + 1))
  (t.allocate (protoObject i)).2

theorem fresh (h : World) :
    let i := h.nodes.length
    h.node i = none ∧ (allocate h).node i = some (closureObject (i+1)) ∧
    (allocate h).node (i+1) = some (protoObject i) ∧
    ∀ j o, h.node j = some o → (allocate h).node j = some o := by
  let fn := closureObject (h.nodes.length + 1)
  have size : (h.allocate fn).2.nodes.length = h.nodes.length + 1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  have last := (h.allocate fn).2.node_allocate (protoObject h.nodes.length)
  change (allocate h).node (h.allocate fn).2.nodes.length = some (protoObject h.nodes.length) at last
  rw [size] at last
  exact ⟨h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) (protoObject h.nodes.length),last,
    fun _ _ hit => Heap.allocate_preserves (Heap.allocate_preserves hit fn) (protoObject h.nodes.length)⟩

def errorRef (h : World) := StringCodes.ref h 36 (key "TypeError") typeId
def ErrorRef (h t : World) :=
  Get getter h 36 (key "TypeError") (.object 36) 3 (.normal (.object typeId),t)

inductive Item where
  | trivia
  | arity (expected : Datum)
  | enumerable (expected : Datum)
  | same (c : Call) (expected : Datum)
  | throws (c : Call)
  | discard
  deriving Repr, Lean.ToExpr

def compare (out : Option (Outcome State Objects.Value)) (want : Datum) : Option World := do
  let (.normal (.primitive d),t) ← out | none
  if Harness.same d want then some t else none

theorem compared (hit : compare out d = some t) :
    out = some (.normal (.primitive d),t) := by
  obtain ⟨⟨c,u⟩,first,rest⟩ := Assign.bind_some_iff.mp hit
  cases c with
  | normal v =>
    cases v with
    | primitive =>
      dsimp only at rest
      split at rest
      next eq =>
        cases (Harness.same_iff _ _).mp eq
        cases rest
        exact first
      next => cases rest
    | _ => cases rest
  | _ => cases rest

def step (h : World) : Item → Option World
  | .trivia => some h
  | .arity d => do
    let u ← select h
    compare (StringScripts.lookup u method.id Assign.lengthKey) d
  | .enumerable d => compare (enumerable h) d
  | .same c d => invokeCheck h c (.same d)
  | .throws c => do
    let u ← errorRef h
    invokeCheck (allocate u) c .typeError
  | .discard => errorRef (allocate h)

inductive Step (h : World) : Item → World → Prop where
  | trivia : Step h .trivia h
  | arity : Selected h u → Get getter u method.id Assign.lengthKey method.value
      3 (.normal (.primitive d),t) → Step h (.arity d) t
  | enumerable : Inspected h (.normal (.primitive d),t) → Step h (.enumerable d) t
  | same : Invoked h c (.same d) t → Step h (.same c d) t
  | throws : ErrorRef h u → Invoked (allocate u) c .typeError t → Step h (.throws c) t
  | discard : ErrorRef (allocate h) t → Step h .discard t

theorem stepped (ok : step h a = some t) : Step h a t := by
  cases a with
  | trivia => cases ok; exact .trivia
  | arity =>
    obtain ⟨_,read,right⟩ := Assign.bind_some_iff.mp ok
    exact .arity (selected read) (StringScripts.lookup_iff.mp (compared right))
  | enumerable => exact .enumerable (inspected (compared ok))
  | same => exact .same (invoked ok)
  | throws =>
    obtain ⟨_,read,right⟩ := Assign.bind_some_iff.mp ok
    exact .throws (StringCodes.referenced read) (invoked right)
  | discard => exact .discard (StringCodes.referenced ok)

abbrev Program := List Item

def run (h : World) : Program → Option World
  | [] => some h
  | a :: rest => (step h a).bind (fun t => run t rest)

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h a u → Runs u xs t → Runs h (a :: xs) t

theorem ran {p : Program} (ok : run h p = some t) : Runs h p t := by
  induction p generalizing h with
  | nil => cases ok; exact .nil
  | cons a xs ih =>
    obtain ⟨_,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def calls : Item → Bool
  | .same .. | .throws .. => true
  | _ => false

def check (p : Program) := p.any calls && (run initial p).isSome
def Verified (p : Program) := p.any calls = true ∧ ∃ t, Runs initial p t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨call,done⟩ := (Bool.and_eq_true _ _).mp ok
  cases hit : run initial p with
  | none => rw [hit] at done; cases done
  | some t => exact ⟨call,t,ran hit⟩

end JsProof.Test262.StringPointApply
