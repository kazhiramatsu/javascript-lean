import Test262ArrayOrderTrace

/-!
Proofs of complete runs include the event order and the source's
own checks of array elements, result flags and the final counter.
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
def Goal.check (h : Memory) (v : V) : Goal → Bool
  | .truth => GeneratorMeta.truth v
  | .same b => Properties.same v (flag b)
  | .result => checkedField h global resultKey (flag true)
  | .resultAccess => checkedField h global resultKey (flag true) &&
      checkedField h global seenKey (flag true)
  | .slots n xs =>
    match v with
    | .object i => checkedField h i lengthKey (num n) &&
        xs.all (fun x => checkedField h i (indexKey x.1) (flag x.2))
    | _ => false

def countCheck (h : Memory) : Option Nat → Bool
  | none => true
  | some n => checkedField h global calledKey (num n)

def observed (p : Program) (t : Trail State) : Bool :=
  match t.result with
  | .normal v => !t.heap.extra.bad && (p.goal.check t.heap v && countCheck t.heap p.count)
  | _ => false

def Program.run (p : Program) : Option (Trail State) := do
  let h ← p.setup
  guard (available p.method h source)
  let tr ← ArrayCallback.run (ops p) h (request p) p.input.length
  guard (observed p tr)
  return tr

def Complete (p : Program) (t : Trail State) :=
  ∃ h, p.setup = some h ∧ available p.method h source = true ∧
    ArrayCallback.Executes (ops p) h (request p) t ∧ Ordered p t ∧
    t.events.length ≤ p.input.length ∧ observed p t = true

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {h : Memory} {r : Trail State} {helper : Bool}

theorem slot_claims {i n xs} (ok : Goal.check h (.object i) (.slots n xs) = true) :
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num n),h) ∧
    ∀ x ∈ xs, Get IteratorCells.invoke h i (indexKey x.1) (.object i)
      h.nodes.length (.normal (flag x.2),h) := by
  rw [Goal.check,Bool.and_eq_true,Values.checked_all] at ok
  exact ⟨checked_get ok.1,fun x found => checked_get (ok.2 x found)⟩

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨_,start,rest⟩ := unpack ok
    obtain ⟨_,got,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨_,start,guarded got,exec,ordered_result exec,bound,guarded seen⟩
  · rintro ⟨h,start,hit,exec,_,bound,ok⟩
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [hit,ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [ok]; rfl

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨ok,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some t => exact ⟨ok,t,run_iff.mp hit⟩
  · rintro ⟨ok,t,done⟩
    rw [run_iff.mpr done]
    exact ⟨ok,rfl⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayOrder
