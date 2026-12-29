import Test262TypedFromEditResult

/-!
Successful returned destinations and post-effect measurements for
ECMA-262 (2025) §23.2.2.1. All callback arguments and effect order are
checked even when the source asserts only destination identity and
length. Each enabled profile requires the matching marked host helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity Witness)
open TypedStaticEdit (Image Painted Edited)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Iteration
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

open TypedStaticGate.Id (src ctor record iter next openIt typed fromFn list root customProto)

def inputs (p : Program) :=
  decide (p.start = p.values.length ∧ p.start ≤ p.maximum.getD p.start ∧
    p.maximum.getD p.start ≤ 4096 ∧ p.start ≤ 5 ∧ p.change.getD 0 < p.start ∧
    p.maximum.isNone = p.change.isNone) && p.values.contains p.trigger &&
    p.values.all (fun n => decide (n ≤ 127))

def verify (p : Program) :=
  inputs p && test p false && test p true

structure Passed (p : Program) : Prop where
  allocation : p.start ≤ p.maximum.getD p.start
  preflight : inputs p = true
  constructor : Created p
  method : ∀ (a b : Image) (fn : Calls State),
    let h := initial p.config a b
    Get fn h typed (key "from") (.object typed) h.nodes.length (.normal (.object fromFn),h) ∧
    Get fn h fromFn (key "call") (.object fromFn) h.nodes.length (.normal (.object fromCall),h)
  orders : ∀ le, ∃ a b z, ResultFacts p le a b z

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨a,little⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨yes,big⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨ready,_⟩ := Bool.and_eq_true_iff.mp yes
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp ready).1
  refine ⟨limits.2.1,yes,created p,lookup p,?_⟩
  intro le
  cases le
  · exact tested big
  · exact tested little

theorem unchanged_after_cut {q : Config} {le : Bool} {a : Image} {i : Nat} (x : Number)
    (inside : i < 10) (cut : a.count (q.layout le) ≤ i) :
    ∀ {S : Type} (h : Heap S) (hook : TypedArrayWrite.Primitive S) (fn : Calls S),
      TypedArrayWrite.setIndexed hook fn (q.layout le) (a.state h) (indexKey i)
        (.primitive (.number x)) (.object q.target) = some (.normal true,a.state h) := by
  intro _ h hook fn
  have saved := TypedStaticEdit.painted (d:=.number x) (TypedStaticEdit.outside cut inside)
  exact saved.indexed rfl fn

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedFromEdit
