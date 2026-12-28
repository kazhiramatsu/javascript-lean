import Test262ArrayOrderMarks

/-!
The boundary test short-circuits a neighbor read. A return in the
gap branch bypasses the write. A store to result continues into
the write. A duplicate bypasses both the neighbor test and the write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open Compound.ArithmeticNumber (sum)
def mismatch (h : Memory) (back byType : Bool) (i : Nat) : Option Bool := do
  let endIndex ← if back then (last h).map (fun n => Value.primitive (.number n))
    else some (num 0)
  if GeneratorMeta.strict (num i) endIndex then return false
  missing h byType (if back then i+1 else i-1)

def setResult (h : Memory) (v : Bool) := setValue h global resultKey (flag v)

def duplicate (h : Memory) : Branch → Option Reply
  | .stop _ _ b => some (.normal (flag b),h)
  | .save _ b => do return (.normal .undef,← setResult h b)

def first (h : Memory) (i marker : Nat) (gap : Bool) : Branch → Option Reply
  | .stop error good _ => do
    if gap then return (.normal (flag error),h)
    return (.normal (flag good),← mark h i marker)
  | .save error _ => do
    let t ← if gap then setResult h error else some h
    return (.normal .undef,← mark t i marker)

def probe (h : Memory) (back : Bool) (m : Monitor) (i : Nat) : Option Reply := do
  let fresh ← missing h m.byType i
  if !fresh then return ← duplicate h m.branch
  let gap ← mismatch h back m.byType i
  first h i m.marker gap m.branch

variable {h t : Memory} {i marker : Nat} {back byType b a c : Bool} {m : Monitor} {out : Reply}

theorem left_start (h : Memory) (byType : Bool) : mismatch h false byType 0 = some false := rfl

theorem right_start {n} (ready : last h = some n)
    (same : GeneratorMeta.strict (num i) (.primitive (.number n)) = true) :
    mismatch h true byType i = some false := by
  rw [mismatch,ready]
  change (if GeneratorMeta.strict (num i) (.primitive (.number n)) then some false
    else missing h byType (i+1)) = _
  rw [same]; rfl

theorem repeated (bad : missing h m.byType i = some false) :
    probe h back m i = duplicate h m.branch := by
  rw [probe,bad]; rfl

theorem first_visit (fresh : missing h m.byType i = some true)
    (gap : mismatch h back m.byType i = some b) :
    probe h back m i = first h i m.marker b m.branch := by
  rw [probe,fresh]
  change (mismatch h back m.byType i).bind (fun flag => first h i m.marker flag m.branch) = _
  rw [gap]; rfl

theorem stop_skips (h : Memory) (i marker : Nat) (error normal dup : Bool) :
    first h i marker true (.stop error normal dup) = some (.normal (flag error),h) := rfl

theorem save_continues (ok : first h i marker true (.save a b) = some out) :
    ∃ u, Set IteratorCells.invoke h global resultKey (flag a) (.object global)
        h.nodes.length (.normal true,u) ∧ Marked u i marker out.2 ∧ out.1 = .normal .undef := by
  obtain ⟨u,write,rest⟩ := unpack ok
  obtain ⟨_,made,done⟩ := unpack rest
  cases done
  exact ⟨u,assigned write,marked made,rfl⟩

theorem normal_writes {branch} (ok : first h i marker false branch = some out) :
    Marked h i marker out.2 := by
  cases branch with
  | stop =>
    obtain ⟨_,made,done⟩ := unpack ok
    cases done
    exact marked made
  | save =>
    obtain ⟨_,made,done⟩ := unpack (show (mark h i marker).bind _ = some out from ok)
    cases done
    exact marked made
end JsProof.Test262.ArrayOrder
