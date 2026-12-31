import Test262SmTypedAcrossRead
import Test262SmTypedAcrossBytes

/-!
Export the donor as a writable global property, then read it through the foreign global environment. Indirect eval applies the foreign native constructor even when the name was read from a caller-side subclass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedWrap (Executed executes)
open TypedArrays.Copy (Route plan)
open TypedArrayIndexRealm (Identity)
open TypedArrayStates (targetId)
open SpeciesConstructor (ctorKey)
open SmTypedClone (Payload)

def slot := key "tarr"

def globalObject : Option ObjectId → Objects.Object
  | none => {}
  | some i => ({} : Objects.Object).put slot (.fresh (.object i))

-- A global-object projection. The two values are references to the
-- donor in the caller and the result in the peer, respectively.
def environment (old : Option ObjectId) : Store :=
  ⟨[globalObject old],()⟩

def Published (a : Witness) :=
  ∀ old, ∀ call : Calls Unit, set call (environment old) 0 slot (.object a.id) (.object 0) 1 =
    some (.normal true,environment (some a.id))

theorem published (a : Witness) : Published a := by
  intro old call
  cases old <;> rfl

def step (a : Witness) (e : Element) (h : Store) : Option (EvalResult.Completion × Store) := do
  let (.normal (.object j),t) ← get deny h 0 slot (.object 0) 1 | none
  guard (j = a.id)
  let .normal created := Route.reply e remote (plan a e) | none
  pure (.normal (.object created.id),t)

def peerEval (p : Program) (a b : Ctor) :=
  let donor := source a p.input
  let h := environment (some donor.id)
  Executed (p.expression.code b.element) (generates b.element)
    (step donor b.element) h (.object remote) h

theorem script_done {p a b} (ok : Checked p) (hit : b ∈ roster .any)
    (live : Initialized b.element (.copy (source a p.input)) (geometry p.input.length)) :
    peerEval p a b := by
  let x := source a p.input
  let h := environment (some x.id)
  have done := (TypedArrays.Copy.returned live remote).1
  have getSource : get deny h 0 slot (.object 0) 1 = some (.normal (.object x.id),h) := rfl
  intro caller
  apply executes (v:=.normal (.object remote)) caller (ok.each hit).2
  change step x b.element h = _
  have yes : (guard (x.id = x.id) : Option Unit) = some () := by
    rw [guard,ite_eq_left (Eq.refl _)]
    rfl
  change Route.reply b.element remote (plan x b.element) = _ at done
  rw [step,getSource,done]
  change ((guard (x.id = x.id) : Option Unit) >>= fun _ =>
    some (EvalResult.Completion.normal (.object remote),h)) = _
  rw [yes]
  rfl

theorem lookup (c : Ctor) :
    TypedArrayIndexRealm.Bound c.element ∧ c.binding = c.base.element.name ∧
    TypedArrayIndexRealm.ctor .other c.element ≠ Identity.mk .caller c.id ∧
    (c.shared = true → c.id ≠ c.base.id) := by
  refine ⟨TypedArrayIndexRealm.bound _,rfl,(fun eq => by cases eq),?_⟩
  intro shared
  cases c with
  | mk e sh => cases sh <;> first | contradiction | cases e <;> decide

end JsProof.Test262.SmTypedAcross
