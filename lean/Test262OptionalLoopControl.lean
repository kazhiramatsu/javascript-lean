import Test262OptionalLoopCounter

/-!
The DO loop reaches its break before evaluating the test. The
ordinary while evaluates the test only once. In the four for-of
wrappers, GetIterator fails on undefined independently of the empty
body and before any prototype can supply an iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
open GeneratorMeta (key num flag ascii)
open JsProof.Values (Text)

theorem do_while (s : Counters) :
    once true (initial s) = some (initial
      {s with count := s.count+1,trace := s.trace ++ [.increment]}) := rfl

theorem while_do (s : Counters) :
    once false (initial s) = some (initial
      {s with count := s.count+1,trace := s.trace ++ [.access] ++ [.increment]}) := rfl

theorem nullish (s : Counters) :
    guardLoop (initial s) = some (initial
      {s with trace := s.trace ++ [.access] ++ [.nullish]}) := rfl

theorem no_second_update (n : Nat) (s : Counters) :
    chain (initial {s with count := n+1}) = some (initial {s with count := n+1}) := rfl

theorem one_getter (s : Counters) :
    chain (initial {s with count := 0}) =
      some (initial {s with count := 1,trace := s.trace ++ [.getter]}) := rfl

structure Batch where
  answers : List Nat
  counters : Counters
  deriving DecidableEq

def reset (h : Store) : Store := {h with extra := {h.extra with count := 0}}

def sequence : Option Batch := do
  let t ← compareLoop (initial {})
  let u ← guardLoop t
  let v ← guardLoop u
  let w ← chain (reset v)
  pure ⟨[t.extra.count,u.extra.count2,v.extra.count2,w.extra.count,w.extra.touched],w.extra⟩

def accesses : List Event := [.access,.increment,.access,.access,.nullish,.access,.nullish,.getter]

theorem sequence_result : sequence = some ⟨[1,0,0,1,0],{count := 1,trace := accesses}⟩ := rfl

def realm : GeneratorMeta.Store :=
  ⟨[{prototype := some 1},{}],()⟩

def unreachable : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def missing (object : Bool) := Optional.field unreachable realm
  (if object then .object 0 else .undef) (key "a") 2

def acquire (available : ForOf.ResultAccess.Base → Bool) (object : Bool) : Option ForOf.Fault :=
  match missing object with
  | some (.normal (.primitive .undef),_) => ForOf.ResultAccess.getIterator available .undef
  | _ => none

theorem throws (available : ForOf.ResultAccess.Base → Bool) (object : Bool) :
    missing object = some (.normal .undef,realm) ∧ acquire available object = some .typeError := by
  cases object <;> exact ⟨rfl,(ForOf.ResultAccess.no_lookup available).2⟩

def fieldErrors : Option (List ForOf.Fault) := do
  let a ← acquire (fun _ => false) true
  let b ← acquire (fun _ => false) true
  let c ← acquire (fun _ => false) false
  let d ← acquire (fun _ => false) false
  pure [a,b,c,d]

def errors : List ForOf.Fault := [.typeError,.typeError,.typeError,.typeError]

theorem all_errors : fieldErrors = some errors := rfl

def inner : GeneratorMeta.Store :=
  ⟨[{properties := [(key "inner",.fresh (.object 1))]},
    {prototype := some 2,properties := [(key "a",.fresh (num 1)),(key "b",.fresh (num 2))]},
    {}],()⟩

def listed : Option (Objects.ForIn.Output Unit) := do
  let (.normal (.object id),h) ← Optional.field unreachable inner (.object 0) (key "inner") 1
    | none
  Objects.ForIn.run Objects.ForIn.still 5 h (Objects.ForIn.start id)

theorem ordered : listed = some ([ascii "a",ascii "b"],inner) := rfl

theorem exact_keys :
    ∀ k, k ∈ [ascii "a",ascii "b"] ↔ Objects.ForIn.Visible inner (some 1) k :=
  ((Objects.ForIn.sound (body := Objects.ForIn.still) (fuel := 5)
    (h := inner) (c := Objects.ForIn.start 1) ordered).exact 1).2.2

end JsProof.Test262.OptionalLoop
