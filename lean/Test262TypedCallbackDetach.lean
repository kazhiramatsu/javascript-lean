import Test262TypedCallbackDetachRead

/-!
The initial count is captured before the first invocation detaches
the buffer. Check the stronger invariant that every callback beyond
that point actually receives undefined as the element, even though
these particular source callbacks observe only the call count.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedCallbackChange (Step Task Ran)
def Program.body (p : Program) (calls _i : Nat) (x : Datum) : Option (List Step × Datum) := do
  guard (calls < 4096)
  if calls = 0 then return ([.detach],p.result)
  guard (x = .undef)
  return ([],p.result)

def Program.task (p : Program) : Task where
  family := p.family
  via := true
  cells := p.cells
  method := p.method
  extra := p.seed.map .primitive
  body := p.body
  count := some p.count

theorem detached {p : Program} {calls i : Nat} {v : Datum} {out : List Step × Datum}
    (called : p.body calls i v = some out) :
    (calls = 0 ∧ out = ([.detach],p.result)) ∨
      (calls ≠ 0 ∧ v = .undef ∧ out = ([],p.result)) := by
  obtain ⟨_,_,rest⟩ := unpack called
  by_cases first : calls = 0
  · rw [ite_eq_left first] at rest
    cases rest
    exact .inl ⟨first,rfl⟩
  rw [ite_eq_right first] at rest
  obtain ⟨_,got,tail⟩ := unpack rest
  cases tail
  by_cases yes : v = .undef
  · exact .inr ⟨first,yes,rfl⟩
  · rw [guard,ite_eq_right yes] at got
    cases got

def verify (p : Program) := p.task.check
def Passed (p : Program) :=
  Ran p.task ∧ ∀ calls i v out, p.body calls i v = some out →
    (calls = 0 ∧ out = ([Step.detach],p.result)) ∨
      (calls ≠ 0 ∧ v = Datum.undef ∧ out = ([],p.result))

theorem sound {p : Program} (ok : verify p = true) : Passed p :=
  ⟨TypedCallbackChange.ran ok,fun _ _ _ _ => detached⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackDetach
