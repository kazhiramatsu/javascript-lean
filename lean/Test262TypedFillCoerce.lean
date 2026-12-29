import Test262TypedFillCoerceObserve

/-!
A reset is consumed by the next assertion. An abrupt completion keeps
the same live receiver. After a successful observation an explicit new
sample is required before the next call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFillCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedSetOffset (Arg Trace argument)
open TypedSetGate (isBig)
open TypedArrays.Ranges (Request Plan Ops Runs prepare)
open TypedSetStore (Concrete admitted)

inductive Cursor where
  | none
  | sample (init : Datum) (used : Bool)

def Cursor.complete : Cursor → Bool
  | .none => true
  | .sample _ used => used

def Claim.next (init : Datum) : Claim → Cursor
  | .same _ => .none
  | _ => .sample init true

def check (k : Family) : Cursor → List Step → Bool
  | state,[] => state.complete
  | state,.reset x :: tail =>
    state.complete && admitted k [x] [] && check k (.sample x false) tail
  | .sample x _,.invoke c :: tail => c.check k x && check k (c.claim.next x) tail
  | .none,.invoke _ :: _ => false

def Ready (e : Element) (f : Factory) : Cursor → Prop
  | .none => True
  | .sample x _ => Concrete [x] [] e f

inductive Steps (k : Family) (e : Element) (f : Factory) : Cursor → List Step → Prop where
  | done {state : Cursor} : state.complete = true → Steps k e f state []
  | reset {state : Cursor} : state.complete = true → Concrete [x] [] e f →
      Steps k e f (.sample x false) tail → Steps k e f state (.reset x :: tail)
  | invoke : Executes k e f x call →
      Steps k e f (call.claim.next x) tail → Steps k e f (.sample x used) (.invoke call :: tail)

theorem runs {k : Family} {e : Element} {f : Factory} {half : Bool} {flags : Features}
    {state : Cursor} {steps : List Step} (ok : check k state steps = true)
    (ready : Ready e f state)
    (seen : e ∈ k.elements half) (choice : f ∈ factories .mutable flags) :
    Steps k e f state steps := by
  induction steps generalizing state with
  | nil => exact .done ok
  | cons step rest ih =>
    cases step with
    | reset x =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
      have r := TypedSetStore.concrete ok.1.2 seen choice
      exact .reset ok.1.1 r (ih ok.2 r)
    | invoke c =>
      cases state with
      | none => cases ok
      | sample x used =>
        rw [check,Bool.and_eq_true] at ok
        refine .invoke (executes ready ok.1 seen choice) (ih ok.2 ?_)
        cases c.claim <;> first | trivial | exact ready

def verify (p : Program) := !p.steps.isEmpty && check p.kind .none p.steps

def Passed (p : Program) :=
  p.steps ≠ [] ∧ ∀ flags half, ∀ f ∈ factories .mutable flags,
    Visits (fun e => Steps p.kind e f .none p.steps) (p.kind.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨?_,fun _ _ _ choice => TypedArrayFamily.visits_iff.mpr
    (fun _ seen => runs ok.2 trivial seen choice)⟩
  intro no;rw [no] at ok;cases ok.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedFillCoerce
