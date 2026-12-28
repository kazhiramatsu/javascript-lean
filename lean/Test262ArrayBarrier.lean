import Test262ArrayBarrierObserved

/-!
Only the sloppy Script has a positive observation. Replaying the
same program with strict assignment is an independent control.
The public verdict requires both derivations from the same setup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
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
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

def Program.run (p : Program) : Option (Trail Phase × Trail Phase) := do
  let h ← p.setup
  guard (field h source (key (methodName p.method)) (.object methodId))
  let ordinary ← evaluate p false h
  guard (observed p ordinary)
  let strict ← evaluate p true h
  guard (throws p.defs strict)
  return (ordinary,strict)

def Complete (p : Program) (sloppy strict : Trail Phase) :=
  ∃ h, p.setup = some h ∧
    Get (call p.defs false) h source (key (methodName p.method)) (.object source)
      h.nodes.length (.normal (.object methodId),h) ∧
    ArrayCallback.Executes (ops p false) h (request p) sloppy ∧ Seen p sloppy ∧
    ArrayCallback.Executes (ops p true) h (request p) strict ∧ Stopped p.defs strict

def verify (mode : Option Bool) (p : Program) :=
  decide (mode = some false) && p.run.isSome

def Passed (mode : Option Bool) (p : Program) :=
  mode = some false ∧ ∃ a b, Complete p a b

variable {p : Program} {a b : Trail Phase} {mode : Option Bool}

theorem complete (ok : p.run = some (a,b)) : Complete p a b := by
  obtain ⟨h,ready,rest⟩ := unpack ok
  obtain ⟨_,found,rest⟩ := unpack rest
  obtain ⟨_,normal,rest⟩ := unpack rest
  obtain ⟨_,works,rest⟩ := unpack rest
  obtain ⟨_,abrupt,rest⟩ := unpack rest
  obtain ⟨_,control,done⟩ := unpack rest
  cases done
  exact ⟨h,ready,Indexed.get_data (of_decide_eq_true (guarded found)) _,
    (evaluate_iff.mp normal).1,seen (guarded works),(evaluate_iff.mp abrupt).1,
    stopped (guarded control)⟩

theorem partial_effect (ok : Complete p a b) :
    ∃ (s : Snapshot) (o : Object), a.heap.extra = .consumed s ∧ s.n = p.defs.requested ∧
      s.after.node source = some o ∧ Arrays.lengthOf o = some (p.defs.fixed+1,true) ∧
      o.own (indexKey p.defs.fixed) = some (.accessor (some control) none true false) ∧
      (∀ m : Arrays.SetLength.Methods Unit,
        Arrays.SetLength.Invoked m source (.assign false (num s.n)) s.before
          (.normal (num s.n),s.after) ∧
        Arrays.SetLength.Invoked m source (.assign true (num s.n)) s.before (.typeError,s.after)) ∧
      b.result = .typeError ∧ ∃ e ∈ b.events, e.index = p.defs.trigger ∧
        e.slot = .typeError ∧ e.call = none := by
  obtain ⟨_,_,_,_,⟨s,_,_,phase,⟨n,o,node,len,kept⟩,_⟩,_,⟨_,bad,_,_,abort⟩⟩ := ok
  exact ⟨s,o,phase,n,node,len,kept,s.evidence.both,bad,abort⟩

theorem sound (ok : verify mode p = true) : Passed mode p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some pair =>
    obtain ⟨a,b⟩ := pair
    exact ⟨ok.1,a,b,complete ran⟩

def Pass (mode : Option Bool) (strict : Bool) (effective : String) : Prop :=
  mode = some strict ∧ strict = false ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed mode p

theorem passOne {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify (some strict) p = true) : Pass (some strict) strict (script strict src) :=
  ⟨rfl,Option.some.inj (sound checked).1,ts,p,lexedWith lexAll bind comment lex strict,
    read,sound checked⟩
end JsProof.Test262.ArrayBarrier
