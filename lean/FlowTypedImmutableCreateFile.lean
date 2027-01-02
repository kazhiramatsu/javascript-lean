import FlowTypedImmutableSequence
import FlowTypedImmutableVisits

/-! The actual certificate uses a staged spelling relation. Keep
the immutable-only feature check and every enabled constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableCreateFlow
open TypedImmutableCreate (IteratorData State Memory Event operations start destination
  point one pair exhausted via ofItems clear)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (Context Frame)
open Objects.TypedArrays.Immutable.Machine (Pending)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
variable {ctx : Context} {h t : Memory} {d : IteratorData} {e : Element} {out : Pending State}
  {events : Column} {q : Frame} {p : TypedImmutableCreate.Program}
open TypedArrayFamily (Family Features)
open TypedImmutableGate (selected)

def Passed (p : TypedImmutableCreate.Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ enabled seed, ImmutableTrial.Visit (execute p seed) (Trial p) enabled

theorem passed_iff : Passed p ↔ TypedImmutableCreate.Passed p := by
  have matchVisit (enabled : Bool) (seed : IteratorData) :
      ImmutableTrial.Visit (execute p seed) (Trial p) enabled ↔
        TypedArrayFamily.Visits (TypedImmutableCreate.Ran p) (Family.all.elements enabled) :=
    ImmutableTrial.visit_exact (fun _ => trial_iff) (fun _ => executed seed)
  constructor
  · intro ok flags yes
    have out := ok flags yes
    let seed : IteratorData := ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩
    exact ⟨out.1,fun enabled => (matchVisit enabled seed).mp (out.2 enabled seed)⟩
  · intro ok flags yes
    have out := ok flags yes
    exact ⟨out.1,fun enabled seed => (matchVisit enabled seed).mpr (out.2 enabled)⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedImmutableCreate.read true items source ∧
    TypedImmutableCreate.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedImmutableCreate.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedImmutableCreate.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedImmutableCreate.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ImmutableCreateFlow
