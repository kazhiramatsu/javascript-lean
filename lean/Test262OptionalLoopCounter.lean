import Test262OptionalAccess
import Test262ForOfResultValue
import ObjectForInAddition

/-!
Closed loop grammar with optional member access in each of the
initializer, test and update positions. Both break bodies skip their
trailing operations. The getter validates its receiver and arguments
before incrementing count. The computed key would increment touched
but it receives control only on an object-valued first result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
open GeneratorMeta (key num flag ascii)

inductive Event where
  | access
  | nullish
  | increment
  | getter
  | index
  deriving DecidableEq

structure Counters where
  count : Nat := 0
  count2 : Nat := 0
  touched : Nat := 0
  trace : List Event := []
  deriving DecidableEq

abbrev Store := Objects.Heap Counters

def initial (s : Counters) : Store := ⟨[
    {properties := [(key "a",.fresh (flag true))]},
    {properties := [(key "a",.accessor (some 2) none true true)]},
    {}],s⟩

def record (h : Store) (e : Event) := {h with extra := {h.extra with trace := h.extra.trace ++ [e]}}

def increment (h : Store) : Store := {h with extra := {h.extra with count := h.extra.count+1}}

def getter : Objects.Calls Counters
  | 2,.object 1,[],h => (.normal .undef,record (increment h) .getter)
  | _,_,_,h => (.typeError,h)

def index : Optional.Index Counters := fun h =>
  some (.normal (Objects.Assign.indexKey h.extra.touched),
    record {h with extra := {h.extra with touched := h.extra.touched+1}} .index)

def nested (h : Store) := Optional.nested getter h (.object 1) (key "a") index 1

theorem touched_skipped (s : Counters) :
    nested (initial s) = some (.normal .undef,initial
      {s with count := s.count+1,trace := s.trace ++ [.getter]}) := by
  exact Optional.skipped_after (call := getter) (v := .object 1) (k := key "a") (fuel := 1)
    (h := initial s) (t := initial {s with count := s.count+1,trace := s.trace ++ [.getter]})
    rfl index

inductive Condition where
  | yes | object | nullish
  deriving DecidableEq

def inspect (h : Store) : Condition → Option (Bool × Store)
  | .yes => some (true,h)
  | .object => do
    let (.normal (.primitive x),t) ← Optional.field getter h (.object 0) (key "a") 1 | none
    pure (x.truth,record t .access)
  | .nullish => do
    let (.normal (.primitive x),t) ← Optional.field getter h .undef (key "a") 1 | none
    pure (x.truth,record t .nullish)

inductive Instruction where
  | incrementAndStop | stopIfPositive | modifySecond
  deriving DecidableEq

def body (h : Store) : Instruction → Bool × Store
  | .incrementAndStop => (false,record (increment h) .increment)
  | .stopIfPositive => (decide (h.extra.count = 0),h)
  | .modifySecond => (true,record {h with extra := {h.extra with count2 := h.extra.count2+1}}
      .increment)

inductive Update where
  | blank | increment | access | chain
  deriving DecidableEq

def update (h : Store) : Update → Option Store
  | .blank => some h
  | .increment => some (record (increment h) .increment)
  | .access => (inspect h .object).map Prod.snd
  | .chain => do
    let (.normal _,t) ← nested h | none
    pure t

structure Loop where
  test : Condition
  instruction : Instruction
  after : Update

def loop (p : Loop) : Nat → Bool → Store → Option Store
  | 0,_,_ => none
  | n+1,skip,h => do
    let (run,t) ← if skip then some (true,h) else inspect h p.test
    if !run then pure t else do
      let (again,u) := body t p.instruction
      if !again then pure u else loop p n false (← update u p.after)

def once (skip : Bool) (h : Store) :=
  loop ⟨.object,.incrementAndStop,.blank⟩ 1 skip h

def guardLoop (h : Store) : Option Store := do
  let (_,t) ← inspect h .object
  loop ⟨.nullish,.modifySecond,.access⟩ 1 false t

def compareLoop (h : Store) := loop ⟨.object,.stopIfPositive,.increment⟩ 2 false h

def chain (h : Store) := loop ⟨.yes,.stopIfPositive,.chain⟩ 2 false h

end JsProof.Test262.OptionalLoop
