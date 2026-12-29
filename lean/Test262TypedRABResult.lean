import Test262TypedRABResultExecution

/-!
Tie the prototype lookup and all observations to the complete source,
including the invalid views. The original backing block remains shared
between calls. Each private result is independent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)

inductive Execution (q : Query) (r : Region) (s : Buffer) (e : Element)
    (le : Bool) (b : Block) : Prop
  | invalid (outside : s.size < r.endPos) (expected : q.expected = none)
      (rejected : validated (r.record e b) = .typeError)
  | complete {n xs t} (length : r.length s.size = some n) (expected : q.expected = some xs)
      (observed : ∀ derived, ∃ prior later, Order e le r s b n xs derived t q.op prior later)

structure Inspected (ds : List Operation) (vs : Views) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (q : Query) : Prop where
  image : Image e le s b
  bound : ds = [q.op]
  inherited : let r := vs.get q.view
              TypedCallback.Inherited ⟨e,r.offset * e.bytes,r.count⟩ q.op.method
  result : Execution q (vs.get q.view) s e le b

variable {ds : List Operation} {vs : Views} {q : Query} {s : Buffer}
  {e : Element} {le : Bool} {b : Block} {p : Script}

theorem executed (image : Image e le s b) (ok : run vs s (format e).big q = true) :
    Execution q (vs.get q.view) s e le b := by
  let r := vs.get q.view
  change (match r.length s.size,q.expected with
    | none,none => true
    | some n,some xs => ((plan q.op r s (format e).big n).run initial).any
        (post q.op (format e).big n xs)
    | _,_ => false) = true at ok
  cases len : r.length s.size with
  | none =>
    rw [len] at ok
    cases checked : q.expected with
    | some => rw [checked] at ok;cases ok
    | none =>
      obtain ⟨outside,bad⟩ := TypedRABStable.invalid image len
      exact .invalid outside checked bad
  | some n =>
    rw [len] at ok
    cases checked : q.expected with
    | none => rw [checked] at ok;cases ok
    | some xs =>
      rw [checked] at ok
      obtain ⟨t,done⟩ := traversed (op:=q.op) (xs:=xs) image len ok
      exact .complete len checked (ordered done)

theorem inspected (image : Image e le s b) (ok : test ds vs s q = true) :
    Inspected ds vs e le s b q := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨bound,num⟩,big⟩ := ok
  have yes : run vs s (format e).big q = true := by
    cases (format e).big
    · exact num
    · exact big
  exact ⟨image,bound,TypedCallback.lookup _ _,executed image yes⟩

def engine (ds : List Operation) (vs : Views) : Engine Query :=
  ⟨test ds vs,Inspected ds vs,fun image ok => inspected image ok⟩

def verify (p : Script) := p.passes (engine p.declarations p.setup.views)
def Passed (p : Script) := IteratorStable.Executed p (engine p.declarations p.setup.views)
theorem sound (ok : verify p = true) : Passed p := IteratorStable.executes ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (source : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,source,sound checked⟩
end JsProof.Test262.TypedRABResult
