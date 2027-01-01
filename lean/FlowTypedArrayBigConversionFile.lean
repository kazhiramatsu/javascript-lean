import FlowTypedArrayBigConversionRun
import FlowTypedCallbackInit
import Test262TypedArrayBigConversion

/-! Prepare the same input bytes for all heaps and retain the ordered
BigInt constructor roster for each mutable factory and byte order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayBigConversionComposition
open TypedArrayBigConversion
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine expansion fetch require)
open Flow (Runs)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {n : Values.Number} {x : Operand} {answer : Verdict}
open TypedArrayFamily (Features Factory Visits visits_iff bigints)
open Objects.TypedArrays (Element)
variable {p : TypedArrayBigConversion.Program} {f : Factory} {le : Bool} {k : Element}

def Visit (p : TypedArrayBigConversion.Program) (f : Factory) (le : Bool) (k : Element) :=
  ∃ mem, TypedFill.Initialized p.sample k f le mem ∧
    let a := p.sample.snapshot k f le mem
    ∀ (S : Type) (h : Objects.Heap S), ∃ final, Trace (fromView a) (fromHeap a h) p.ops final

theorem visit_iff : Visit p f le k ↔ TypedArrayBigConversion.Visit p f le k := by
  constructor
  · rintro ⟨bytes,init,all⟩
    refine ⟨bytes,TypedFill.initialized_iff.mp init,?_⟩
    intro a S h
    obtain ⟨_,ran⟩ := all S h
    exact ⟨_,trace_iff.mp ran,ran.preserves⟩
  · rintro ⟨bytes,init,all⟩
    refine ⟨bytes,TypedFill.initialized_iff.mpr init,?_⟩
    intro a S h
    obtain ⟨_,ran,_⟩ := all S h
    exact ⟨_,trace_iff.mpr ran⟩

def Verified (p : TypedArrayBigConversion.Program) :=
  ∀ (flags : Features) (le : Bool) (f : Factory),
    f ∈ TypedArraySetup.factories .mutable flags → Visits (Visit p f le) bigints

theorem verified_iff : Verified p ↔ TypedArrayBigConversion.Verified p :=
  ⟨fun all flags le f choice => visits_iff.mpr fun k hit =>
      visit_iff.mp (visits_iff.mp (all flags le f choice) k hit),
    fun all flags le f choice => visits_iff.mpr fun k hit =>
      visit_iff.mpr (visits_iff.mp (all flags le f choice) k hit)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (BigIntScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayBigConversion.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayBigConversion.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : BigIntScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayBigConversion.pass_cut bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayBigConversionComposition
