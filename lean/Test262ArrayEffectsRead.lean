import Test262ArrayEffectsInput

/-!
Assertions distinguish truth testing from SameValue. A property
observation names the actual result variable. No side effects or
new declarations are permitted between these observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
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
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
namespace Read

def prop : Reader Key := fun t => do
  if let some u := take [.dot,.word "length"] t then return (lengthKey,u)
  let (i,t) ← small (← take [.lb] t)
  guard (i < Arrays.maxLength)
  return (indexKey i,← take [.rb] t)

def bound (c : Capture) (name : String) : Bool :=
  match c with
  | .bind x => x == name
  | _ => false

def testClause (vars : Variables) (c : Capture) : Reader Claim := fun t => do
  if let some u := take same t then
    let (x,u) ← word u
    if bound c x then
      let (k,u) ← prop u
      let (d,u) ← value (← take [.comma] u)
      return (.property k d,← endAssertion u)
    guard (vars.any fun pair => pair.1 == x)
    let (d,u) ← value (← take [.comma] u)
    return (.variableIs x (some d),← endAssertion u)
  let (x,u) ← word (← take [.word "assert",.lp] t)
  guard (vars.any fun pair => pair.1 == x)
  return (.variableIs x none,← endAssertion u)

def claims (vs : Variables) (c : Capture) : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (first,t) ← testClause vs c t
    return first::(← claims vs c n t)

def needsChecks : Capture → Bool
  | .same _ | .truth => false
  | _ => true

end Read

def parse (t : Tokens) : Option Program := do
  let ((vars,f,o),t) ← Read.setup t
  let ((m,d,c),t) ← Read.capture o vars t
  guard (m.folds == (f.params.length == 4))
  let rest ← Read.claims vars c 9 t
  guard (!Read.needsChecks c || !rest.isEmpty)
  return ⟨vars,f,o,m,d,c,rest⟩

theorem at_least_one {t p} (ok : parse t = some p) :
    Read.needsChecks p.capture = true → p.checks ≠ [] := by
  obtain ⟨⟨⟨_,_,_⟩,_⟩,_,rest⟩ := unpack ok
  obtain ⟨⟨⟨_,_,_⟩,_⟩,_,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨checks,_,rest⟩ := unpack rest
  obtain ⟨_,guard',eq⟩ := unpack rest
  cases eq
  intro needs empty
  have yes := guarded guard'
  simp only at needs empty
  rw [needs,empty] at yes
  cases yes
end JsProof.Test262.ArrayEffects
