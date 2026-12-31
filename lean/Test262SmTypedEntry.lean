import Test262SmTypedEntryRead
import Test262SmTypedEntryForward

/-!
Exact constructor-entry failures. Returning a primitive from the iterator method stops before capture. Numeric views reject BigInt only after fully draining the one-element iterator. The helper in a shared constructor stops inside its native construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


def Both (z : Int) (c : Ctor) :=
  SmTypedShell.Bound c.base ∧
  (Arrays.literal (some 15) [some (.primitive (.big z))] = some (literal z) ∧
    Get call (world c z) 21 (key "values") (.object 21) 2 (.normal (.object 16),world c z) ∧
    call 16 (.object 21) [] (world c z) = (.normal (.object 22),supplied c z true)) ∧
  ∀ explicit, ∃ t, Failed c z explicit t ∧
    ∀ rest, route c z explicit rest = some (.typeError,t)

theorem both (z : Int) : SmTypedShell.Complete .any (Both z) 2 := by
  apply SmTypedShell.complete_iff.mpr
  intro c member
  refine ⟨SmTypedShell.bound _,routed _ _,?_⟩
  intro explicit
  obtain ⟨t,checked⟩ := failed member z explicit
  exact ⟨t,checked,checked.dispatch⟩

def approved : Program → Bool
  | .plain [] => false
  | .plain (x::xs) => (SmTypedLoop.drain ((x::xs).map Atom.value)).isSome
  | .big => true

def Runs : Program → Prop
  | .plain [] => False
  | .plain (x::xs) => PrimitiveCases (x::xs)
  | .big => SmTypedShell.Complete .any (Both 1) 2

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | big => exact ⟨fun _ => both 1,fun _ => rfl⟩
  | plain xs =>
    cases xs with
    | nil => exact ⟨(fun h => by cases h),False.elim⟩
    | cons x xs =>
      rw [approved,Runs,← primitive_iff]
      cases SmTypedLoop.drain ((x::xs).map Atom.value) with
      | none => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
      | some u => cases u;exact ⟨fun _ => rfl,fun _ => rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedEntry
