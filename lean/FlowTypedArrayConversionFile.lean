import FlowTypedArrayConversionRun
import Test262TypedArrayConversion

/-! Both the helper and the Script are supplied by the caller. For
each byte order and Float16 availability, visit the constructors in
helper order and run each column. The same verification yields the
dense forEach trace used by the existing Test262 proof. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}
open ByteConversions (Table)
open DataViewFlow (Trace)
open TypedArrayFamily (Family Features)
open TypedArrayVisits (visit visit_iff)
variable {p : TypedArrayConversion.Program} {table : Table} {xs ys : Column} {i j : Nat}

structure Checked (p : TypedArrayConversion.Program) (t : Table) : Prop where
  valid : ByteConversions.Valid t
  count : p.claims.length = p.action.count
  sequence : ∀ half little, Trace (visit (callback p t little) (fields half)) () (fields half) ()

theorem member (f : Field) : f ∈ fields true := by cases f <;> decide

theorem checked_iff : Checked p table ↔ Verified p table := by
  constructor
  · intro ok
    exact ⟨ok.valid,ok.count,fun f le => (callback_iff ok.count).mp
      ((visit_iff.mp (ok.sequence true le)).2 f (member f))⟩
  · intro ok
    exact ⟨ok.valid,ok.count,fun _ le => visit_iff.mpr ⟨rfl,
      fun f _ => (callback_iff ok.count).mpr (ok.complete f le)⟩⟩

theorem Checked.counts (checked : Checked p table) (flags : Features) (half : Bool) :
    flags.direct = [.passthrough] ∧ (fields half).map element = Family.numeric.elements half ∧
    (fields half).length * (Objects.DenseForEach.events 0 table.values).length =
      if half then 560 else 504 := by
  refine ⟨flags.only_passthrough,constructors half,?_⟩
  have total := (checked_iff.mp checked).counts half
  rw [← constructors,List.length_map] at total
  exact total

theorem Checked.executed (checked : Checked p table) (f : Field) : Executed p table f :=
  (checked_iff.mp checked).executed f

def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, ByteConversions.Parsed helper t ∧
    LexedWith (TypedArrayConversionScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Checked p t

theorem pass_iff {helper : String} {strict : Bool} {effective : String} :
    Pass helper strict effective ↔ TypedArrayConversion.Pass helper strict effective :=
  ⟨fun ⟨a,b,ts,p,t,source,l,r,x⟩ => ⟨a,b,ts,p,t,source,l,r,checked_iff.mp x⟩,
    fun ⟨a,b,ts,p,t,source,l,r,x⟩ => ⟨a,b,ts,p,t,source,l,r,checked_iff.mpr x⟩⟩

theorem pass_cut {helper src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayConversion.Program}
    (harness : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayConversionScan.lexCut a b body = .ok ts)
    (parsed : parse ts = some program) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  pass_iff.mpr (TypedArrayConversion.pass_cut harness bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayConversionComposition
