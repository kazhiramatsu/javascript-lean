import Test262AsyncNullRead
import Test262AsyncCloseModel

/-!
Object 0 is the iterable, 1 the iterator, 2 and 3 its two methods,
4 the ordinary next result, and 5 the accessor for the return property.
The remaining identities are reserved for abrupt completions. Every
method and getter preserves its actual receiver and argument list in
the shared iterator memory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open AsyncClose (Memory Store Entry Exit Step ResultValue iteratorKey nextKey
  returnKey doneKey valueKey)

def Getter.result : Getter → ResultValue
  | .null => .normal (.primitive .null)
  | .undef => .normal .undef
  | .flag => .normal (.primitive (.flag true))
  | .raises => .throwValue (.object 9)

def Getter.exit : Getter → Exit
  | .null | .undef => .normal ()
  | .flag => .typeError
  | .raises => .throwValue (.object 9)

def initial (p : Program) (m : Memory) : Store :=
  { extra := m, nodes := [
      { properties := [(iteratorKey,.fresh (.object 2))] },
      { properties := [(nextKey,.fresh (.object 3)),(returnKey,.accessor (some 5) none true true)] },
      {}, {},
      { properties := [(valueKey,.fresh (.primitive (.number (Values.Number.ofNat p.value)))),
                       (doneKey,.fresh (.primitive (.flag false)))] },
      {}, {}, {}, {}, {}, {}, {}, {}, {} ] }

def call (p : Program) : Objects.Calls Memory := fun id receiver args h =>
  let v := if id == 5 then p.getter.result else AsyncClose.output .absent id
  (v,AsyncClose.record h id receiver args (id == 5))

def get (p : Program) (h : Store) (id : Nat) (k : Objects.Key) :=
  Objects.get (call p) h id k (.object id) 1

def beginNext (p : Program) (m : Memory) : Option Store := do
  let (.normal (.object 2),h) ← get p (initial p m) 0 iteratorKey | none
  let (.normal (.object 1),h) := call p 2 (.object 0) [] h | none
  let (.normal (.object 3),h) ← get p h 1 nextKey | none
  let (.normal (.object 4),h) := call p 3 (.object 1) [] h | none
  return h

def afterNext (p : Program) (h : Store) : Option (Values.Number × Step × Store) := do
  let (.normal (.primitive (.flag false)),h) ← get p h 4 doneKey | none
  let (.normal (.primitive (.number n)),h) ← get p h 4 valueKey | none
  let (step,t) ← AsyncClose.close (call p) AsyncClose.callable (AsyncClose.iterate h)
    1 (.normal ()) 1
  return (n,step,t)

def opened (p : Program) (m : Memory) : Store :=
  AsyncClose.record (AsyncClose.record (initial p m) 2 (.object 0) [] false) 3 (.object 1) [] false

def closed (p : Program) (m : Memory) : Store :=
  AsyncClose.record (AsyncClose.iterate (opened p m)) 5 (.object 1) [] true

theorem reached_next (p : Program) (m : Memory) :
    beginNext p m = some (opened p m) := rfl

theorem read_return (p : Program) (m : Memory) :
    get p (AsyncClose.iterate (opened p m)) 1 returnKey =
    some (p.getter.result,closed p m) := rfl

theorem null_preserves {S : Type} {h t : Objects.Heap S} {invoke : Objects.Calls S}
    {id fuel : Nat} (callable : Nat → Bool) (prior : Exit)
    (read : Objects.get invoke h id returnKey (.object id) fuel =
      some (.normal (.primitive .null),t)) :
    AsyncClose.close invoke callable h id prior fuel = some (.done prior,t) :=
  AsyncClose.after_get read

theorem reached_break (p : Program) (m : Memory) :
    afterNext p (opened p m) =
      some (Values.Number.ofNat p.value,.done p.getter.exit,closed p m) := by
  cases p with
  | mk n g i j => cases g <;> rfl

theorem access_order (p : Program) (m : Memory) :
    (opened p m).extra.calls = m.calls ++ [⟨2,.object 0,[]⟩,⟨3,.object 1,[]⟩] ∧
    (opened p m).extra.iterations = m.iterations ∧
    (opened p m).extra.writes = m.writes ∧
    (closed p m).extra.calls = (opened p m).extra.calls ++ [⟨5,.object 1,[]⟩] ∧
    (closed p m).extra.iterations = m.iterations + 1 ∧
    (closed p m).extra.writes = m.writes + 1 ∧
    (closed p m).nodes = (initial p m).nodes := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact List.append_assoc m.calls [⟨2,.object 0,[]⟩] [⟨3,.object 1,[]⟩]

end JsProof.Test262.AsyncNull
