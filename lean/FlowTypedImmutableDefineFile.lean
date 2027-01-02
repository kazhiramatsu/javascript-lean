import FlowTypedImmutableDefineRun
import FlowTypedImmutableVisits

/-! The staged source spelling and the immutable-only harness are
both part of the conclusion, for each Reflect configuration. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Objects.TypedArrays.Immutable (World)
open Objects.TypedArrays (Element Witness)
open TypedImmutableDefine (copies changes failures denied unchanged Complete)
open TypedImmutableGate (full)
open Flow (Runs)
variable {le : Bool} {e : Element} {w z : World} {kinds : Witness}
  {p : TypedImmutableDefine.Program}

def Passed (p : TypedImmutableDefine.Program) :=
  ∀ reflect, ImmutableTrial.Suite (execute p reflect) (Trial p)

theorem passed_iff : Passed p ↔ TypedImmutableDefine.Passed p := by
  have eq (r : Bool) :
      ImmutableTrial.Suite (execute p r) (Trial p) ↔ TypedImmutableDefine.Passed p :=
    ImmutableTrial.suite_iff (fun _ _ => trial_iff) (fun _ _ => executed r)
  exact ⟨fun all => (eq true).mp (all true),fun ok r => (eq r).mpr ok⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedImmutableDefine.read true items source ∧
    TypedImmutableDefine.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedImmutableDefine.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedImmutableDefine.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedImmutableDefine.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ImmutableDefineFlow
