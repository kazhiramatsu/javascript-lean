import FlowResizeLocateOrdinary

/-! Preserve source chunks and their name bindings before running
the mutation and inspection schedule for every enabled constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open IteratorLocate (Piece Script Linked)

def Passed (items : List Piece) (p : Script) :=
  (∃ rest, items = .setup p.setup :: rest ∧ Linked [] rest p.actions) ∧
    ResizeSequence.Executed (lens p.setup.views) p.actionsOnly

theorem passed_iff {items : List Piece} {p : Script} :
    Passed items p ↔ IteratorLocate.Passed items p :=
  ⟨fun ⟨bindings,ran⟩ => ⟨bindings,ResizeSequence.executed_iff.mp ran⟩,
    fun ok => ⟨ok.bindings,ResizeSequence.executed_iff.mpr ok.executed⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells IteratorLocate.read true items source ∧
    IteratorLocate.grouped items = some p ∧ Passed items p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorLocate.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : IteratorLocate.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (IteratorLocate.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeLocate
