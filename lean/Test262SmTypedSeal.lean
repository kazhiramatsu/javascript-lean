import Test262SmTypedSealRead

/-!
The assignment to c must throw in strict code. Tie that precondition to the Script mode and require a complete traversal of all blocks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

theorem traceReady {n cs s h t k} (r : Ready h) (tr : Trace n cs s h t k) : Ready k := by
  induction tr with
  | done => exact r
  | @cons s c u h cs t k _ _ _ ih => exact ih (moves c r).2

theorem blocks_iff {xs : List Block} {h} (r : Ready h) :
    xs.all Block.valid = true ↔ ∃ k, Visits Block.Runs xs h k ∧ Ready k := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done,r⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,block_iff x r]
    constructor
    · rintro ⟨⟨i,first,valid⟩,tail⟩
      obtain ⟨t,rest,safe⟩ := (ih valid).mp tail
      exact ⟨t,.more first rest,safe⟩
    · rintro ⟨t,tr,safe⟩
      cases tr with
      | more first rest =>
        obtain ⟨u,trace⟩ := first.trace
        have valid := traceReady r trace
        exact ⟨⟨_,first,valid⟩,(ih valid).mpr ⟨t,rest,safe⟩⟩

def approved (p : Program) := p.blocks.all Block.valid

def Runs (p : Program) := ∃ k, Visits Block.Runs p.blocks HarnessSelf.initial k ∧ Ready k

theorem approved_iff {p} : approved p = true ↔ Runs p := blocks_iff SmIntrinsicError.initial

def Pass (strict : Bool) (source : String) :=
  strict = true ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass true (script true raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens true,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) : strict = true ∧
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨mode,ts,p,spelling,read,checked⟩ := ok
  exact ⟨mode,ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedSeal
