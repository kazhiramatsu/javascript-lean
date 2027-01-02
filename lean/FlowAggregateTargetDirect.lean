import FlowAggregateTargetBuild

/-!
Direct calls and construction use the same active AggregateError
intrinsic. The instanceof projection reads its prototype on the
constructed heap, then tests the result's first parent with the same
single-step walk bound as the underlying fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
open ErrorRender (text noGetters)
open ErrorIdentity (seed Ready Target prototypeKey)
open ErrorBrandComposition (place place_iff)
open ErrorRenderComposition (normal normal_iff)
open AggregateFields (Store Message V ctor empty)
open AggregateTarget (Sites start target sites input custom post newId choose)
open GlobalVisibility (varKey)
variable {h t : Store} {i j : ObjectId} {v : V} {x : Option Nat}
  {vs ws : List V} {n expected : Nat}

open AggregateTarget (instanceOps parentOf active)
open Flow.PrototypeGraph (direct)
open AggregateFieldsComposition (build build_iff built)

def walk (id want : ObjectId) : Operation (List ObjectId) Bool :=
  .read fun w => fetch (w.node id) fun o =>
    match o.prototype with
    | none => .done (.normal false)
    | some j => if j == want then .done (.normal true)
                else .blocked "one-step prototype budget"

theorem walk_eq (id want : ObjectId) (w : Store) :
    effect (walk id want) w = Objects.HasInstance.follow parentOf want 1 w id := by
  rw [walk,effect,Objects.HasInstance.follow,parentOf]
  cases w.node id with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.map,Bind.bind,Option.bind]
    cases o.prototype with
    | none => rfl
    | some j => dsimp only; cases (j == want) <;> rfl

def member (id : ObjectId) : Operation (List ObjectId) Bool :=
  (AnnexIteration.read noGetters ctor prototypeKey (.object ctor) 1).bind fun
  | .normal (.object parent) => walk id parent
  | .throwValue e => .done (.throwValue e)
  | _ => .done .typeError

theorem member_eq (id : ObjectId) (w : Store) :
    effect (member id) w =
      Objects.HasInstance.run instanceOps w (.object ctor) (.object id) := by
  rw [member,sequence,AnnexIteration.read_eq]
  change (_ >>= _) =
    (Objects.get noGetters w ctor prototypeKey (.object ctor) 1 >>=
      Objects.HasInstance.next instanceOps id)
  apply continue_eq
  rintro ⟨out,u⟩
  cases out with
  | normal value =>
    cases value with
    | object parent => exact walk_eq id parent u
    | _ => rfl
  | _ => rfl

theorem member_iff :
    Trace (member i) h (.normal true) t ↔
      Objects.HasInstance.run instanceOps h (.object ctor) (.object i) = some (.normal true,t) := by
  rw [Trace,trace_iff,member_eq]

def Direct (h : Store) (nt : Option ObjectId) (m : Message) :=
  active nt = ctor ∧ ∃ id u,
    Trace (build m) h id u ∧ Trace (direct id) u (.normal (.object AggregateFields.p)) u ∧
    Trace (member id) u (.normal true) u

theorem direct_iff {nt : Option ObjectId} {m : Message} (ok : Ready h) (good : m.good = true) :
    Direct h nt m ↔ AggregateTarget.Direct h nt m := by
  constructor
  · rintro ⟨same,i,u,path,parent,member⟩
    obtain ⟨rfl,rfl⟩ := (build_iff ok good).mp path
    exact ⟨same,AggregateFields.copy ok good,parent_iff.mp parent,member_iff.mp member⟩
  · rintro ⟨same,copy,parent,seen⟩
    exact ⟨same,_,_,built copy,parent_iff.mpr parent,member_iff.mpr seen⟩

theorem call_construct {m : Message} (ok : Ready h) (good : m.good = true) :
    Direct h none m ∧ Direct h (some ctor) m :=
  let pair := AggregateTarget.call_construct ok good
  ⟨(direct_iff ok good).mpr pair.1,(direct_iff ok good).mpr pair.2⟩

end JsProof.Test262.AggregateTargetComposition
