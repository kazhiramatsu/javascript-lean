import FlowGlobalPrimitiveEvaluate
import FlowGlobalPrimitiveFields
import FlowGlobalPrimitiveEnumerate

/-!
Compile each source query into operations on the corresponding
standard projection. The comparisons use the values read by the VM.
For an enabled mode, success recovers both the exact comparisons
and the original effect at the very same final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

def initial : Script → Store
  | .fields x .. | .hidden x | .refused x _ | .removed x _ => root x
  | .infinity .. => GlobalPrimitive.numeric
  | _ => root .undef

def run (call : Hook) (proto : Option ObjectId) (strict : Bool) (fuel : Nat) :
    Script → Code Store Unit
  | .fields x w e c => fields call proto x w e c
  | .infinity tag finite nan => infinity call tag finite nan
  | .refused x tag => refused call x tag
  | .removed x ans => removed x ans
  | .hidden x => hidden call x fuel
  | .missing n tag => missing call n tag
  | .chain n m => chain call n m
  | .throughAlias n => alias call n
  | .evaluated tag src => evaluated call strict tag src

def Executed (strict : Bool) (call : Hook) (proto : Option ObjectId) (p : Script) (t : Store) :=
  ∃ n, Trace (run call proto strict n p) (initial p) () t

theorem independent {a : Prop} : (∃ _ : Nat, a) ↔ a :=
  ⟨fun ⟨_,proof⟩ => proof,fun proof => ⟨0,proof⟩⟩

theorem committed_same {slot : Variable}
    (a : Committed x slot v h t) (b : Committed x slot v h u) (call : Hook) : t = u :=
  (Prod.mk.inj ((a.2 call).1.deterministic (b.2 call).1)).2

theorem pinned {P : Store → Prop} (ok : P u) (force : P t → t = u) : t = u ↔ P t :=
  ⟨fun eq => eq.symm ▸ ok,force⟩

theorem run_iff (enabled : p.mode.allows strict = true) :
    Executed strict call proto p t ↔ p.Agrees ∧ Effect strict call proto p t := by
  cases p with
  | fields x w e c =>
    unfold Executed;dsimp only [initial,run]
    rw [independent,fields_iff]
    obtain ⟨f,free,save,read⟩ := GlobalPrimitive.descriptor x proto
    apply and_congr_right;intro _
    apply pinned
    · exact ⟨f,free,save,read call⟩
    · exact fun a => committed_same a.2.2.1 save call
  | infinity tag finite nan =>
    unfold Executed;dsimp only [initial,run]
    rw [independent,infinity_iff]
    obtain ⟨f,ctor,pos,_⟩ := GlobalPrimitive.positive_infinity call
    exact and_congr_right fun _ => pinned ⟨rfl,f.load call,ctor,pos⟩ And.left
  | refused x tag =>
    cases strict with
    | true => cases enabled
    | false =>
      unfold Executed;dsimp only [initial,run]
      rw [independent,refused_iff]
      have fixed := root_fixed x
      apply and_congr_right;intro _
      apply pinned
      · exact ⟨fixed.assign_iff.mpr rfl,fixed.load call⟩
      · exact fun a => (fixed.retained a.1).1
  | removed x ans =>
    cases strict with
    | true => cases enabled
    | false =>
      unfold Executed;dsimp only [initial,run]
      rw [independent,removed_iff,Effect,(root_fixed x).remove,Option.some.injEq,
        Prod.mk.injEq,eq_comm (a:=root x)]
      exact and_congr_right fun _ =>
        ⟨fun eq => ⟨rfl,rfl,eq⟩,fun b => b.2.2⟩
  | hidden x =>
    unfold Executed;dsimp only [initial,run]
    exact hidden_iff.trans (and_iff_right trivial).symm
  | missing n tag =>
    cases strict with
    | true => cases enabled
    | false =>
      unfold Executed;dsimp only [initial,run]
      rw [independent,missing_iff]
      have fixed := declared_fixed .undef .missing false
      apply and_congr_right;intro _
      apply pinned
      · exact ⟨fixed.assign_iff.mpr rfl,fixed.load call,GlobalPrimitive.initial_var _ _ _ call⟩
      · exact fun a => (fixed.retained a.1).1
  | chain n expected =>
    cases strict with
    | true => cases enabled
    | false =>
      unfold Executed;dsimp only [initial,run]
      rw [independent,chain_iff]
      have fact := GlobalPrimitive.chain (num n) .undef call
      exact and_congr_right fun _ => pinned fact fun a => committed_same a.2 fact.2 call
  | throughAlias n =>
    cases strict with
    | false => cases enabled
    | true =>
      unfold Executed;dsimp only [initial,run]
      rw [independent,alias_iff]
      have fact := GlobalPrimitive.alias_strict (num n) .undef call
      exact (pinned fact fun a => committed_same a.1 fact.1 call).trans (and_iff_right trivial).symm
  | evaluated tag src =>
    unfold Executed;dsimp only [initial,run]
    rw [independent,evaluated_iff,GlobalPrimitive.Program.Agrees,and_assoc]
    apply and_congr_right;intro _
    apply and_congr_right;intro eq
    subst src
    apply pinned
    · exact ⟨(root_fixed .undef).load call,GlobalPrimitive.eval_var strict,
        (GlobalPrimitive.direct_var strict call).2.1⟩
    · exact fun a => (Prod.mk.inj a.2.1.2.2.2.1).2

end JsProof.Test262.GlobalPrimitiveComposition
