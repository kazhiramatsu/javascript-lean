import FlowTypedIterCoreParent
import FlowTypedCallbackInit

/-! Each factory / element pair selects the method before independent
little- and big-endian runs of the same source observations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCoreComposition
open TypedIterCore
open TypedArrayIndex (Snapshot)
open IteratorIndexed (initial install base layout)
open StringScripts (World proto getter)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Iter (Row)
open Flow.Linear (Code effect fetch)
open DataViewFlow (Trace)
variable {p : TypedIterCore.Program} {k : IterKind} {a : Snapshot}
  {e : Element} {f : Factory}
open TypedRangeComposition (member Linked member_iff)

def Observations (p : TypedIterCore.Program) (a : Snapshot) :=
  match p.expected with
  | none => Related p.kind
  | some xs => Seen a p.kind p.input.cells xs

theorem observations_iff : Observations p a ↔ Observed p a := by
  unfold Observations Observed
  cases p.expected with
  | none => exact related_iff
  | some => exact seen_iff

def select (p : TypedIterCore.Program) (e : Element) (_ : Factory) :=
  member (method p.kind).key (method p.kind) e

def Paths (p : TypedIterCore.Program) (e : Element) (f : Factory) :=
  let s := p.input.sample
  Linked (method p.kind).key (method p.kind) (s.request.layout e f) (s.record e f).capacity ∧
  ∀ le, ∃ mem, TypedFill.Initialized s e f le mem ∧ Observations p (s.snapshot e f le mem)

theorem visit_iff : (Trace (select p e f) () () () ∧ Paths p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨op,member,run⟩
    refine ⟨member_iff.mp ⟨op,member⟩,fun le => ?_⟩
    obtain ⟨mem,init,ok⟩ := run le
    exact ⟨mem,TypedFill.initialized_iff.mp init,observations_iff.mp ok⟩
  · intro visit
    obtain ⟨op,member⟩ := member_iff.mpr visit.selected
    refine ⟨op,member,fun le => ?_⟩
    obtain ⟨mem,init,ok⟩ := visit.ran le
    exact ⟨mem,TypedFill.initialized_iff.mpr init,observations_iff.mpr ok⟩

def Checked (p : TypedIterCore.Program) := TypedWindowComposition.Across p.input.family (select p) (Paths p)

theorem checked_iff : Checked p ↔ Passed p :=
  TypedWindowComposition.across_iff (fun _ _ => visit_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedIterCore.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedIterCore.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedIterCoreComposition
