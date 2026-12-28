import Test262ArrayPrepareRealm

/-!
ECMA-262 §§13.3.6 and 13.3.8. The callee was read before the
argument. ResolveBinding and GetValue throw inside the harness
closure before entering any array callback method, even in sloppy code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open Objects.Compound.Env (Record Context Resolves)

def scope : List Compound.Env.Record := [.frame 0,.object global false]

def context (strict : Bool) : Context State where
  name := ascii "foo"
  strict := strict
  unscopables := 0
  calls := IteratorCells.invoke
  load _ _ := none
  store _ _ _ := none
  referenceError := exception referenceProto

def unbound (h : Memory) := search h global (key "foo") h.nodes.length = some none

theorem unresolved_read (h : Memory) (strict : Bool) (missing : unbound h) :
    Resolves (context strict) h scope (.normal none,h) ∧
    Compound.Env.read (context strict) h none =
      some (.throwValue (exception referenceProto h).1,(exception referenceProto h).2) := by
  unfold unbound at missing
  constructor
  · apply Resolves.next (t:=h)
    · rfl
    apply Resolves.next (t:=h) _ .absent
    rw [Compound.Env.has,show Key.string (context strict).name = key "foo" from rfl,missing]
    rfl
  · rfl

def prototype := some arrayProto
def absentRealm (m : Method) (o : Object) :=
  installed m o plain (variableSlot plain (key "arr") (.object source))

def missingArgument (n : Nat) (m : Method) : Option Memory := do
  let o ← Arrays.construct prototype [num n]
  let h := absentRealm m o
  guard (available m h source)
  let .none ← search h global (key "foo") h.nodes.length | none
  let (e,t) := exception referenceProto h
  guard (freshError t e referenceProto)
  return t

def FailedArgument (n : Nat) (m : Method) (t : Memory) :=
  ∃ o, Arrays.Constructs prototype [num n] (some o) ∧
    let h := absentRealm m o
    available m h source = true ∧ unbound h ∧
    freshError t (exception referenceProto h).1 referenceProto = true ∧
    t = (exception referenceProto h).2

theorem missing_iff {n m t} : missingArgument n m = some t ↔ FailedArgument n m t := by
  constructor
  · intro ok
    obtain ⟨o,made,rest⟩ := unpack ok
    obtain ⟨_,hit,more⟩ := unpack rest
    obtain ⟨x,absent,last⟩ := unpack more
    cases x with
    | some => cases last
    | none =>
      obtain ⟨_,seen,done⟩ := unpack last
      cases done
      exact ⟨o,Arrays.construct_iff.mp made,guarded hit,absent,guarded seen,rfl⟩
  · rintro ⟨o,made,found,miss,seen,rfl⟩
    unfold unbound at miss
    rw [missingArgument,made.run]
    dsimp only [Bind.bind,Option.bind]
    rw [found,miss,seen]
    rfl

theorem before_callback {n m t} (ok : FailedArgument n m t) (strict : Bool) :
    ∃ o, Arrays.Constructs prototype [num n] (some o) ∧
    let h := absentRealm m o
    Get IteratorCells.invoke h source (key (methodName m)) (.object source)
      h.nodes.length (.normal (.object methodId),h) ∧
    Resolves (context strict) h scope (.normal none,h) ∧
    Compound.Env.read (context strict) h none =
      some (.throwValue (exception referenceProto h).1,t) := by
  obtain ⟨o,built,avail,absent,_,rfl⟩ := ok
  exact ⟨o,built,installed_get avail,unresolved_read _ strict absent⟩
end JsProof.Test262.ArrayPrepare
