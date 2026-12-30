import Test262SmGeneratorJobRealm

/-!
Async generator return awaits a scalar even when no explicit await appears. The pending next subscription therefore runs only after the resume job completes the request. The script returns the child promise and has no $DONE requirement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorJob
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto
  generatorCtor generatorProto generatorBase)
open AsyncGeneratorBrand (Phase Slots)

inductive Job where
  | resume
  | inspect (expected : Text)

abbrev Table := Async.State Job

structure State where
  phase : Phase := .start
  requests : List Nat := []
  table : Table := {}
  heap : Heap Unit := started.2.heap
  checked : Option Bool := none

def textResult (x : Text) := Async.Outcome.fulfilled (.scalar (.text x))
def stage (x : Text) : Table := ({} : Table).alloc.alloc.notify 1 [] (textResult x)

def request (x : Text) : Option State := do
  let pending := ({} : Table).alloc
  let .normal () := AsyncGeneratorBrand.validate none (some (slots .start)) | none
  let resolved ← pending.alloc.settle pending.fresh (textResult x)
  let tasks ← resolved.subscribe pending.fresh .resume
  return {phase := .executing,requests := [0],table := tasks}

def sleeping (x : Text) : State :=
  {phase := .executing,requests := [0],table := {stage x with queue := [(.resume,textResult x)]}}

def subscribe (s : State) (expected : Text) : Option State := do
  let t ← s.table.alloc.subscribe 0 (.inspect expected)
  return {s with table := t}

def before (x expected : Text) : State :=
  let s := sleeping x
  {s with table := s.table.alloc.put 0 (.pending [.inspect expected])}

def sink (_ : Nat) (_ : V) (_ : List V) (h : Heap Unit) : Outcome Unit V := (.typeError,h)

def respond (s : State) (x : Text) : Option State := do
  let .executing := s.phase | none
  let [id] := s.requests | none
  let draining := {s with phase := Phase.draining}
  let (j,t) := IteratorResult.create draining.heap objectProto (.primitive (.text x)) true
  let (.normal .undef,u) ← Objects.get sink t j (key "then") (.object j) 2 | none
  let table ← draining.table.settle id (.fulfilled (.object j))
  return {draining with phase := .completed, requests := [], table, heap := u}

def observerResult (success : Bool) : Async.Outcome :=
  if success then .fulfilled (.scalar .undef) else .rejected (.testError 0)

def inspect (s : State) (j : Nat) (expected : Text) : Option State := do
  let (.normal (.primitive (.text v)),t) ← Objects.get sink s.heap j (key "value") (.object j) 1 | none
  let success := Text.equal expected v
  let table ← s.table.settle 2 (observerResult success)
  return {s with table,heap := t,checked := some success}

def tick (s : State) : Option State := do
  let (tag,value) :: rest := s.table.queue | none
  let t := {s with table := {s.table with queue := rest}}
  match tag,value with
  | .resume,.fulfilled (.scalar (.text x)) => respond t x
  | .inspect expected,.fulfilled (.object j) => inspect t j expected
  | _,_ => none

def deliveredValue (x : Text) : Async.Outcome := .fulfilled (.object (packaged x).1)

def between (x expected : Text) : State :=
  let s := before x expected
  let popped := {s.table with queue := []}
  {phase := .completed,requests := [],heap := (packaged x).2,
   table := popped.notify 0 [.inspect expected] (deliveredValue x)}

def finalState (x expected : Text) : State :=
  let s := between x expected
  let popped := {s.table with queue := []}
  let ok := Text.equal expected x
  {s with checked := some ok,table := popped.notify 2 [] (observerResult ok)}

theorem suspended (x expected : Text) :
    request x = some (sleeping x) ∧
    (sleeping x).table.lookup 0 = some (.pending []) ∧
    subscribe (sleeping x) expected = some (before x expected) ∧
    (before x expected).table.lookup 0 = some (.pending [.inspect expected]) ∧
    (before x expected).table.lookup 1 = some (.settled (textResult x)) ∧
    (before x expected).table.lookup 2 = some (.pending []) ∧
    (before x expected).table.queue = [(.resume,textResult x)] ∧
    (before x expected).requests = [0] ∧ (before x expected).checked = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resumed (x expected : Text) :
    tick (before x expected) = some (between x expected) ∧
    (between x expected).phase = .completed ∧ (between x expected).requests = [] ∧
    (between x expected).table.lookup 0 = some (.settled (deliveredValue x)) ∧
    (between x expected).table.lookup 2 = some (.pending []) ∧
    (between x expected).table.queue = [(.inspect expected,deliveredValue x)] ∧
    (between x expected).checked = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compared (x expected : Text) :
    tick (between x expected) = some (finalState x expected) ∧
    (finalState x expected).checked = some (Text.equal expected x) ∧
    (finalState x expected).table.lookup 2 =
      some (.settled (observerResult (Text.equal expected x))) ∧
    (finalState x expected).table.queue = [] ∧ tick (finalState x expected) = none := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  let t := between x expected
  let popped := {t.table with queue := []}
  change ((popped.settle 2 (observerResult (Text.equal expected x))) >>= fun table =>
    some ({t with checked := some (Text.equal expected x), table} : State)) = _
  have valid : (observerResult (Text.equal expected x)).supported = true := by
    cases Text.equal expected x <;> rfl
  rw [Async.State.settle_pending (s := popped) (ks := []) (id := 2) rfl _ valid]
  rfl

theorem unhandled (x expected : Text) :
    (finalState x expected).table.unhandled = (if Text.equal expected x then [] else [2]) := by
  change (if (observerResult (Text.equal expected x)).isRejection && ([] : List Job).isEmpty
    then [2] else []) = _
  cases Text.equal expected x <;> rfl

end JsProof.Test262.SmGeneratorJob
