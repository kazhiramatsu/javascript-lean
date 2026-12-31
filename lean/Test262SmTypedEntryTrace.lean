import Test262SmTypedEntryValues
import Test262Reflexivity

/-!
Each constructor resolves its prototype, captures next, drains both the value and done results, then allocates and converts. The exact trace and the unbounded operational relation rule out lookup, iterator, and allocation failures.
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


set_option maxHeartbeats 1800000

def late (c : Ctor) (z : Int) (explicit : Bool) :=
  match run c z explicit with
  | none => none
  | some out => some (out.phase, out.status, out.heap.extra.history,
      out.heap.extra.cursor.source, out.heap.extra.bad, out.heap.nodes.length)

theorem reopened : (fun (c : Ctor) (z : Int) => late c z true) =
    (fun _ z => some (.put,.typeError,events z true,none,false,27)) := by kernel_rfl

theorem from_array : (fun (c : Ctor) (z : Int) => late c z false) =
    (fun _ z => some (.put,.typeError,events z false,none,false,27)) := by kernel_rfl

structure Failed (c : Ctor) (z : Int) (explicit : Bool) (t : Memory) : Prop where
  entry : TypedArrays.Entry.Enter (some 10) (.object (request explicit).arg)
    (.ok (.input (request explicit).arg))
  numeric : TypedArrayWrite.isBig c.element = false
  conversion : TypedArrayWrite.scalar (TypedArrayWrite.isBig c.element) (.big z) = some .typeError
  bounded : run c z explicit = some ⟨.put,.typeError,t⟩
  path : Constructs numbers c.element (request explicit) (begin c z explicit) ⟨.put,.typeError,t⟩
  history : t.extra.history = events z explicit
  ended : t.extra.cursor.source = none
  valid : t.extra.bad = false
  allocations : t.nodes.length = 27

theorem numeric {c : Ctor} {g} (member : c ∈ roster g) :
    TypedArrayWrite.isBig c.element = false := by
  obtain ⟨a,b⟩ := SmTypedShell.no_bigint member
  cases e : c.element <;> first | rfl | exact False.elim (a e) | exact False.elim (b e)

theorem failed {c : Ctor} {g} (member : c ∈ roster g) (z : Int) (explicit : Bool) :
    ∃ t, Failed c z explicit t := by
  have done : late c z explicit = some (.put,.typeError,events z explicit,none,false,27) := by
    cases explicit
    · exact congrFun (congrFun from_array c) z
    · exact congrFun (congrFun reopened c) z
  have noBig := numeric member
  unfold late at done
  cases r : run c z explicit with
  | none => rw [r] at done;cases done
  | some result =>
    cases result with
    | mk p status h =>
      rw [r] at done
      dsimp only at done
      obtain ⟨rfl,rfl,record,empty,valid,size⟩ :
          p = .put ∧ status = .typeError ∧ h.extra.history = events z explicit ∧
          h.extra.cursor.source = none ∧ h.extra.bad = false ∧ h.nodes.length = 27 := by
        injection done with eq
        exact (Prod.mk.inj eq).elim fun a rest =>
          (Prod.mk.inj rest).elim fun b tail =>
            (Prod.mk.inj tail).elim fun d u =>
              (Prod.mk.inj u).elim fun f k => ⟨a,b,d,f,Prod.mk.inj k⟩
      exact ⟨h,.object,noBig,by rw [noBig];rfl,r,TypedArrays.ObjectInput.evaluated r,
        record,empty,valid,size⟩

theorem only {c z explicit t} (ok : Failed c z explicit t) {out}
    (other : Constructs numbers c.element (request explicit) (begin c z explicit) out) :
    out = ⟨.put,.typeError,t⟩ :=
  other.unique ok.path

end JsProof.Test262.SmTypedEntry
