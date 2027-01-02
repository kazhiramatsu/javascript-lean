import FlowTypedViewLengthExecution

/-! Restore the full binary tree from the policy-checked schedules.
At each attempt both choices recurse over every remaining suffix.
Even an assertion before the first attempt is checked on a real run. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open Objects.DataViews (toIndex)

def Total (l : Layout) (call : Objects.Calls Unit) (ss : List Step)
    (b : Block) (x : Option Nat) :=
  ∀ schedule : List Bool, schedule.length = attempts ss →
    ∃ t v, Run l true call ss (b,x,schedule) (t,v,[])

theorem all_runs (ok : Safe l b x ss) (call : Objects.Calls Unit) :
    Total l call ss b x := by
  intro bits length
  induction ok generalizing bits with
  | done =>
    cases bits with
    | nil => exact ⟨_,_,empty.mpr rfl⟩
    | cons => cases length
  | declare _ ih =>
    obtain ⟨t,v,did⟩ := ih bits length
    exact ⟨t,v,declare.mpr did⟩
  | expect eq get _ ih =>
    obtain ⟨t,v,did⟩ := ih bits length
    exact ⟨t,v,expect.mpr ⟨⟨_,eq,fun _ => rfl,get⟩,did⟩⟩
  | attempt valid _ idx room pos neg _ _ yes no =>
    cases bits with
    | nil => cases length
    | cons bit rest =>
      cases bit with
      | true =>
        obtain ⟨t,v,did⟩ := yes rest (Nat.succ.inj length)
        exact ⟨t,v,resize.mpr ⟨_,_,idx,fun _ => ⟨valid,room⟩,pos,did⟩⟩
      | false =>
        obtain ⟨t,v,did⟩ := no rest (Nat.succ.inj length)
        exact ⟨t,v,resize.mpr ⟨_,_,idx,fun _ => ⟨valid,room⟩,neg,did⟩⟩

theorem branch (ok : Total l call (.attempt req y z :: ss) b x)
    (idx : toIndex (req.numeric l.kind) = .ok n)
    (change : Resize bufferId b n allow (allow,t)) :
    Total l call ss t (assign l x (if allow then y else z)) := by
  intro bits len
  obtain ⟨last,v,ran⟩ := ok (allow::bits) (congrArg Nat.succ len)
  obtain ⟨m,u,eq,_,moved,rest⟩ := resize.mp ran
  cases eq.symm.trans idx
  cases moved.unique change
  exact ⟨last,v,rest⟩

theorem total_iff : Total l call ss b x ↔ Safe l b x ss := by
  refine ⟨fun ok => ?_,fun h => all_runs h call⟩
  induction ss generalizing b x with
  | nil => exact .done
  | cons op tail ih =>
    have len := List.length_replicate (n:=attempts tail) (a:=true)
    cases op with
    | declare =>
      refine .declare (ih ?_)
      intro bits size
      obtain ⟨t,v,ran⟩ := ok bits size
      exact ⟨t,v,declare.mp ran⟩
    | expect =>
      obtain ⟨_,_,witness⟩ := ok _ len
      obtain ⟨⟨amount,key,precise,get⟩,_⟩ := expect.mp witness
      cases precise rfl
      refine .expect key get (ih ?_)
      intro bits size
      obtain ⟨t,v,ran⟩ := ok bits size
      exact ⟨t,v,(expect.mp ran).2⟩
    | attempt =>
      obtain ⟨_,_,witness⟩ := ok (true::_) (congrArg Nat.succ len)
      obtain ⟨n,_,idx,guard,_,_⟩ := resize.mp witness
      obtain ⟨valid,room⟩ := guard rfl
      have pos := Objects.Resizable.Resize.transferred (id:=bufferId) room
      have neg := Objects.Resizable.Resize.unavailable (id:=bufferId) room
      exact .attempt valid ((TypedArrayResize.exact_index valid _).symm.trans idx) idx room
        pos neg (ih (branch ok idx pos)) (ih (branch ok idx neg))

end JsProof.Test262.TypedViewLengthComposition
