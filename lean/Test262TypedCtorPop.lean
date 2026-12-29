import Test262TypedCtorPopRun

/-!
After pop-driven collection, the machine has actually emptied the
captured array and left the one-element argument unchanged. The
same next binding is retained on the shared iterator prototype.
Reconstruct each physical output for every numeric constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedCtorObject (State Memory Event emit answer unsupported small)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open IteratorPlan (staticRead static_get)

def test (p : Program) (e : Element) :=
  decide (TypedArrayWrite.isBig e = false ∧ normalize e (raw p) = some (expected p))

def checks (p : Program) (z : End State) :=
  match z.heap.extra.place with
  | none => false
  | some a => decide (Completed p z a) && (Family.numeric.elements true).all (test p)

def verify (p : Program) :=
  match invoke p with
  | none => false
  | some z => checks p z

structure Executed (p : Program) (z : End State) (a : Place) (e : Element) : Prop where
  numeric : TypedArrayWrite.isBig e = false
  execution : Constructs ops e request (initial p) z
  only : ∀ other, Constructs ops e request (initial p) other → other = z
  length : (a.view e).length = some p.length
  physical : ∀ le, ∃ log, Committed (a.view e) le p.length z.heap.extra.raw (expected p) [] log ∧
    DataViews.Admits DataViews.Update.word log

def Passed (p : Program) := Installed p ∧ ∃ (z : End State) (a : Place), z.heap.extra.place = some a ∧
    Completed p z a ∧ TypedCtorObject.Identity z.heap a.target ∧
    ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
      ∀ half, Visits (Executed p z a) (Family.numeric.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases ran : invoke p with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    have yes : checks p z = true := ok
    rw [checks] at yes
    cases slot : z.heap.extra.place with
    | none => rw [slot] at yes;cases yes
    | some a =>
      rw [slot] at yes
      obtain ⟨trace,audit⟩ := Bool.and_eq_true_iff.mp yes
      have all := of_decide_eq_true trace
      obtain ⟨_,_,_,_,cells,count,room,size,limit,_,_,_,_,shape⟩ := of_decide_eq_true trace
      refine ⟨installed p (Nat.le_trans (Nat.le_of_eq size) limit),z,a,slot,all,
        TypedCtorObject.identity shape,fun f => ⟨f.only_passthrough,fun half =>
          TypedArrayFamily.visits_iff.mpr ?_⟩⟩
      intro e selected
      have valid := (Family.numeric.admitted _ _).mp selected
      have enabled := (Family.numeric.admitted e true).mpr ⟨valid.1,.inl rfl⟩
      obtain ⟨numeric,norm⟩ := of_decide_eq_true ((Values.checked_all _ _).mp audit e enabled)
      have run := (width e).construction (TypedArrays.ObjectInput.evaluated ran)
      have len := (a.size e).trans (congrArg some count)
      refine ⟨numeric,run,fun _ other => other.unique run,len,?_⟩
      intro le
      rw [cells]
      obtain ⟨log,wrote⟩ := commit (start:=[]) (Nat.le_trans limit (by decide)) len
        (Nat.le_of_eq room) norm le (by intro _ no;cases no)
      exact ⟨log,wrote,wrote.admits⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorPop
