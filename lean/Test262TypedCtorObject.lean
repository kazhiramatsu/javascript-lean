import Test262TypedCtorObjectStorage

/-!
Success of the complete generated callback for both helper rosters,
including deterministic construction, all source effects, result
identity, length, inherited properties and all observed reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End Phase)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open Iteration
open GeneratorControl (Flow)

def verify (p : Program) :=
  match invoke p.source with
  | none => false
  | some z => finish p z && audited p

structure Performed (p : Program) (z : End State) (a : Place) (e : Element) : Prop where
  executed : Constructs (ops p.source) e request (initial p.source) z
  only : ∀ y, Constructs (ops p.source) e request (initial p.source) y → y = z
  family : TypedArrayWrite.isBig e = p.source.big
  receiver : Receiver a p.n e
  reads : physical p z a e

def Passed (p : Program) :=
  ∃ z a, Result p z a ∧ ∀ flags : Features,
    flags.direct = [Factory.passthrough] ∧
    ∀ half, Visits (Performed p z a) (p.source.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases ran : invoke p.source with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨complete,storedAll⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,done⟩ := finished complete
    refine ⟨z,a,done,fun f => ⟨f.only_passthrough,fun half =>
      TypedArrayFamily.visits_iff.mpr ?_⟩⟩
    intro e selected
    have execution := (width p.source e).construction (TypedArrays.ObjectInput.evaluated ran)
    obtain ⟨tag,norm⟩ := tested storedAll selected
    exact ⟨execution,fun _ other => other.unique execution,tag,length done e,stored done norm⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorObject
