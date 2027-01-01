import FlowTypedIndexRealmLookup
import FlowTypedCallbackInit
import Test262TypedArrayIndexRealm

/-! A constructor visit starts from live bytes and ends on the same
foreign view with detached capacity. Any external heap, ordinary
receiver and conversion hook can be used. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}
variable {p : TypedArrayIndexRealm.Program} {k : Element} {le : Bool}

def Iteration (p : TypedArrayIndexRealm.Program) (le : Bool) (k : Element) :=
  ∃ mem, TypedFill.Initialized p.live k .passthrough le mem ∧
    ∀ (call : Objects.Calls Unit) (S : Type) (e : Env S),
      Flow.VM.Trace expansion (Flow.VM.start (invoke call e k p.actions)
        (p.live.snapshot k .passthrough le mem))
        (Flow.VM.start (.done ()) (p.off.snapshot k .passthrough le mem))

theorem iteration_iff : Iteration p le k ↔ TypedArrayIndexRealm.Iteration p le k := by
  constructor
  · rintro ⟨mem,init,all⟩
    have source := TypedFill.initialized_iff.mp init
    have ready : TypedArrayIndex.Prepared p.off k .passthrough le mem :=
      ⟨source.allocated,source.length,source.initialized,fun _ => TypedArraySetup.detach _ _,
        fun no => (by cases no)⟩
    have ran := all (fun _ _ _ h => (.typeError,h)) Unit
      ⟨⟨[],()⟩,fun _ _ => none,TypedArrayOrdinary.start⟩
    exact ⟨foreign_step ready,mem,ready,(invoke_iff.mp ran).2⟩
  · rintro ⟨_,mem,ready,obs⟩
    exact ⟨mem,TypedFill.initialized_iff.mpr (TypedArrayIndexRealm.live ready),
      fun _ _ _ => invoke_iff.mpr ⟨rfl,obs⟩⟩

structure Verified (p : TypedArrayIndexRealm.Program) : Prop where
  single : p.family ≠ .all
  ready : p.off.check = true
  visits : ∀ half little : Bool, Visits (Iteration p little) (p.family.elements half)

theorem verified_iff : Verified p ↔ TypedArrayIndexRealm.Verified p :=
  ⟨fun ⟨single,ready,runs⟩ => ⟨single,ready,fun half le =>
      visits_iff.mpr fun k hit => iteration_iff.mp (visits_iff.mp (runs half le) k hit)⟩,
    fun ⟨single,ready,runs⟩ => ⟨single,ready,fun half le =>
      visits_iff.mpr fun k hit => iteration_iff.mpr (visits_iff.mp (runs half le) k hit)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayIndexRealm.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayIndexRealm.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayIndexRealm.pass_cut bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayIndexRealmComposition
