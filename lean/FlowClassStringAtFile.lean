import FlowClassStringAtSeries

/-! Parsed scripts have the same result under all admissible renderings. Unparsed ASTs can differ exactly at the representability guard. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

def Complete (p : Program) := ∀ spell, (∀ q, Marked (spell q)) → Trace spell p

theorem accepted_iff {p} : Complete p ↔ check p = true :=
  ⟨fun all => (trace_iff (spell := fun _ => standIn) (fun _ => marked)).mp
      (all (fun _ => standIn) (fun _ => marked)),
   fun ok _ marks => (trace_iff marks).mpr ok⟩

theorem complete_iff {ts p} (read : parse ts = some p) : Complete p ↔ Verified p :=
  accepted_iff.trans (parsed_check read)

theorem raw_difference : Verified emptyScript ∧ ¬ Complete emptyScript :=
  ⟨empty_gap.1,fun run => Bool.noConfusion (empty_gap.2.symm.trans (accepted_iff.mp run))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringAtPrimitive.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff r).mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,(complete_iff r).mpr w⟩⟩

end JsProof.Test262.StringAtPrimitive.AtFlow
