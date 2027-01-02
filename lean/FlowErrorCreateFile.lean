import FlowErrorCreateRun

/-!
Quantify over the same five layouts as the source-level witness.
The standard case is one of those layouts. No specific placement or
representation of an implementation-defined stack property is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCreateCopyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text Datum)
open Objects.Enumerate (Created onlyNames)
open ErrorReceiverBag (key V Memory Events handler)
open ErrorReceiverBagComposition (assign getter fire assign_iff getter_iff dispatches)
open ErrorCreateCopy (Layout setter start newItem literal)
open Flow.OrdinaryAccess (fresh)
variable {h t : Memory} {i j : ObjectId} {k : Key} {s : Text}
  {p : ErrorCreateCopy.Program} {l : Layout} {o : Objects.Object}

def Verified (p : ErrorCreateCopy.Program) :=
  ErrorReceiverBagComposition.Created p.message ∧ ∀ shape, Witness p shape

theorem verified_iff : Verified p ↔ ErrorCreateCopy.Verified p :=
  and_congr ErrorReceiverBagComposition.created_iff
    ⟨fun paths layout => witness_iff.mp (paths layout),
     fun paths layout => witness_iff.mpr (paths layout)⟩

theorem layouts : Verified p ↔
    Witness p .ordinary ∧ Witness p (.data true) ∧ Witness p (.data false) ∧
      Witness p (.accessor true) ∧ Witness p (.accessor false) := by
  constructor
  · intro seen; exact ⟨seen.2 _,seen.2 _,seen.2 _,seen.2 _,seen.2 _⟩
  · rintro ⟨standard,dataFirst,dataLast,hookFirst,hookLast⟩
    refine ⟨ErrorReceiverBagComposition.created _,?_⟩
    intro layout
    cases layout with
    | ordinary => exact standard
    | data b => cases b <;> assumption
    | accessor b => cases b <;> assumption

open ErrorCreateCopy (lexAll parse check)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass_iff {strict src} : Pass strict src ↔ ErrorCreateCopy.Pass strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,verified_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,verified_iff.mpr ran⟩

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : ErrorCreateCopy.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,
    verified_iff.mpr (ErrorCreateCopy.verified accepted)⟩

end JsProof.Test262.ErrorCreateCopyComposition
