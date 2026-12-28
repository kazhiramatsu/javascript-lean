import Test262ArrayZeroRules

/-!
Each normal execution exposes the result value and the final heap.
The isArray projection uses the allocation brand table. A matching
prototype alone does not suffice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
def allocated (h : Memory) (i : ObjectId) : Bool := h.extra.destinations.any fun j => decide (i = j)

def Check.accept (h : Memory) (v : V) : Check → Bool
  | .truth => GeneratorMeta.truth v
  | .marker name b =>
    decide (v = .undef) && decide (name = ascii "undefined") &&
      checkedField h global accessedKey (flag b)
  | .array =>
    match v with
    | .object i => allocated h i
    | _ => false
  | .arrayLength observe n =>
    match v with
    | .object i => (!observe || allocated h i) && checkedField h i lengthKey (num n)
    | _ => false

def accept (p : Program) (r : Trail State) : Bool :=
  match r.result with
  | .normal v => !r.heap.extra.bad && p.goal.accept r.heap v
  | _ => false

def Program.run (p : Program) : Option (Trail State) := do
  let (i,h) ← p.setup
  guard (ArrayInherited.lookup p.method p.receiver.direct i h)
  let tr ← evaluate p i h
  guard (accept p tr)
  return tr

def Observed (p : Program) (r : Trail State) :=
  ∃ v, r.result = .normal v ∧ r.heap.extra.bad = false ∧ p.goal.accept r.heap v = true

def Complete (p : Program) (r : Trail State) :=
  ∃ i h, p.setup = some (i,h) ∧ ArrayInherited.lookup p.method p.receiver.direct i h = true ∧
    ArrayCallback.Executes (ops p i) h (request p i) r ∧
    r.events.length ≤ p.bound ∧ Observed p r

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ r, Complete p r

variable {p : Program} {r : Trail State} {helper : Bool}

theorem accept_iff : accept p r = true ↔ Observed p r := by
  unfold Observed
  cases result : r.result with
  | normal v =>
    rw [accept,result,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · exact fun yes => ⟨v,rfl,yes⟩
    · rintro ⟨w,eq,ok⟩
      cases eq
      exact ok
  | _ =>
    rw [accept,result]
    constructor
    · intro no; cases no
    · rintro ⟨_,eq,_⟩; cases eq

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨⟨i,h⟩,start,rest⟩ := unpack ok
    obtain ⟨_,found,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨steps,room⟩ := execute_iff.mp ran
    exact ⟨i,h,start,guarded found,steps,room,accept_iff.mp (guarded seen)⟩
  · rintro ⟨i,h,start,lookup,run,cap,seen⟩
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [lookup,execute_iff.mpr ⟨run,cap⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [accept_iff.mpr seen]; rfl

theorem no_visits (ok : Complete p r) (over : p.receiver.direct = false)
    (map : p.method = .map) :
    r.events = [] ∧ ∃ i, r.result = .normal (.object i) ∧
      r.heap.node i = some (Arrays.build (some arrayProto) 0 []) ∧ allocated r.heap i = true := by
  obtain ⟨_,_,start,_,ran,bound,v,normal,_⟩ := ok
  have ev := execute_iff.mpr ⟨ran,bound⟩
  obtain ⟨_,_,j,_,_,rfl,_,created,brand⟩ := inherited_zero map over start ev normal
  refine ⟨zero_view over ev,j,normal,created,?_⟩
  rw [allocated,brand,List.any_cons,decide_eq_true (Eq.refl j)]; rfl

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
end JsProof.Test262.ArrayZero
