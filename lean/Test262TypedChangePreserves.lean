import Test262TypedChangePreservesRead
import Test262TypedChangePreservesBytes

/-!
§§23.2.3.32–33, 23.2.3.36. The first result is discarded.
The identity checks each compare a distinct result object with the
original receiver, even when all elements are unchanged. Once a result
is discarded the fresh scratch slot may be recycled. The backing bytes
of every surviving object remain in the state passed to the next call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreserves
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open DataViews.Fresh (Confined commit)
open TypedColumn (Writes normalize)
open TypedWith (Image)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedSpan (Every every)
open TypedChange (Action Row Answer Method Opens)
open TypedCtorNew (Source Made)

def source (xs : Column) : Source := .list true xs

def snapshot (xs : Column) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) :=
  ((source xs).sample e).snapshot e f le mem

def Call (xs : Column) (e : Element) (f : Factory) (a : Action) :=
  let req := ((source xs).sample e).request
  Opens a (req.layout e f) (req.capacity e)

inductive Serial (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Bytes → List Action → Prop where
  | done : Image (snapshot xs e f le mem) xs → Serial xs e f le mem []
  | more {mem : Bytes} {op : Action} {ops : List Action} {log : History} :
      Call xs e f op →
      Image (snapshot xs e f le mem) xs →
      Independent (snapshot xs e f le mem).record xs.length →
      Stored e xs.length le (row xs op).expected (row xs op).expected log →
      Method (row xs op) (snapshot xs e f le mem) log →
      (∀ pick, Admits pick log → After (row xs op) (snapshot xs e f le mem) log pick) →
      (∀ pick, Admits pick log →
        Serial xs e f le (commit mem (output (row xs op) (snapshot xs e f le mem)).view.buffer pick log) ops) →
      Serial xs e f le mem (op::ops)

variable {xs : Column} {e : Element} {f : Factory} {half le : Bool} {mem : Bytes}

theorem serial (seen : e ∈ Family.numeric.elements half) (ops : List Action)
    (valid : ∀ op ∈ ops, (row xs op).valid = true)
    (read : Image (snapshot xs e f le mem) xs) : Serial xs e f le mem ops := by
  induction ops generalizing mem with
  | nil => exact .done read
  | cons a ops ih =>
    have admitted := ((Family.numeric.admitted e half).mp seen).1
    have included := (Family.numeric.admitted e true).mpr ⟨admitted,.inl rfl⟩
    let r := row xs a
    have ok : r.valid = true := valid a (.head _)
    rw [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have accept := (checked_all _ _).mp ok.2 e included
    rw [Row.accept,Bool.and_eq_true,decide_eq_true_eq] at accept
    have request := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accept.1).1).1
    have opens : Call xs e f a := TypedChange.opens a (TypedArraySetup.in_bounds request f)
    have free : Independent (snapshot xs e f le mem).record xs.length :=
      ⟨show TypedArrayStates.targetId ≠ TypedSpecies.resultId from by decide,
       show TypedArrayStates.bufferId ≠ TypedSpecies.outputBuffer from by decide⟩
    have ran := TypedChange.answered (r:=r) (a:=snapshot xs e f le mem)
      read ok.1.1 free ok.1.2 accept.2
    obtain ⟨log,stored,action,next⟩ := (preserved ran ok.1.1 read).history
    apply Serial.more (log:=log) opens read free stored action next
    intro pick agree
    have out := next pick agree
    exact ih (fun y m => valid y (.tail _ m)) out.2.1

def VisitsAll (p : Program) (f : Factory) (le : Bool) (e : Element) :=
  ∃ mem, Made (source p.initial) e f le mem ∧
    Serial p.compared e f le mem (p.ignored :: p.probes)

def Passed (p : Program) :=
  p.compared = p.initial ∧ p.probes.isEmpty = false ∧
    ∀ flags : Features, flags.immutable = false → ∀ half le,
      Every (fun f => Visits (VisitsAll p f le) (Family.numeric.elements half)) flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨same,count⟩,allowed⟩ := ok
  have eligible := (checked_all _ _).mp allowed
  refine ⟨same.symm,count,fun flags off half le => every fun f selected =>
    TypedArrayFamily.visits_iff.mpr fun e active => ?_⟩
  obtain ⟨_,memory,made,read,_⟩ := TypedChange.invoke (flags:=flags) (f:=f)
    (eligible p.ignored (.head _)) active (fun _ => off) selected le
  refine ⟨memory,made,?_⟩
  rw [← same]
  exact serial active _ eligible read

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedChangePreserves
