import FlowIntrinsicPath
import FlowIntrinsicPublish
import Test262IntrinsicTypeRun

/-!
Without a var declaration, evaluation reads the path once. With a var,
the initializer resolves the path, assigns the result and reads the
variable back. A second NaN comparison reads the same operand again,
on the post-initialization heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicTypeComposition
open Objects IntrinsicType IntrinsicPlans
open IntrinsicOwn (HasSlot Reads)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {gl i j : ObjectId}
  {path : IntrinsicType.Path} {claim : IntrinsicType.Claim} {calls : Callability}
  {v x : V} {p : IntrinsicType.Program} {probe : Probe} {shape : IntrinsicType.Shape}

def operand (gl : ObjectId) (c : IntrinsicType.Claim) : Code S V :=
  match c.alias with
  | none => resolve gl c.source
  | some x => read gl (key x)

theorem operand_iff : Runs sys (operand gl claim) h v t ↔ Operand h gl claim v ∧ h = t := by
  rw [operand,Operand]
  cases claim.alias with
  | none => exact resolve_iff
  | some => exact read_iff

def firstRead (gl : ObjectId) (c : IntrinsicType.Claim) : Code S V :=
  (resolve gl c.source).bind fun v =>
    match c.alias with
    | none => .done v
    | some x => seq (put gl (key x) v) (read gl (key x))

theorem first_iff (decl : Declared h gl claim) (path : Resolves h gl claim.source v) :
    Runs sys (firstRead gl claim) h x t ↔
      Initialized h t gl claim v ∧ Operand t gl claim v ∧ v = x := by
  rw [firstRead,Runs.bind_iff,Initialized,Operand]
  cases name : claim.alias with
  | none =>
    constructor
    · rintro ⟨_,_,read,last⟩
      obtain ⟨hit,rfl⟩ := resolve_iff.mp read
      cases last
      exact ⟨rfl,path,resolved_unique path hit⟩
    · rintro ⟨rfl,_,rfl⟩; exact ⟨_,_,resolve_iff.mpr ⟨path,rfl⟩,.done⟩
  | some alias =>
    constructor
    · rintro ⟨_,_,get,rest⟩
      obtain ⟨hit,rfl⟩ := resolve_iff.mp get
      cases resolved_unique path hit
      obtain ⟨_,set,read⟩ := seq_iff.mp rest
      have init := (put_iff (decl alias name)).mp set
      have eq := deterministic (read_iff.mpr ⟨init.ready.read,rfl⟩) read
      cases eq.2
      exact ⟨init,init.ready.read,eq.1⟩
    · rintro ⟨published,ready,rfl⟩
      exact ⟨_,_,resolve_iff.mpr ⟨path,rfl⟩,
        seq_iff.mpr ⟨_,written published,read_iff.mpr ⟨ready,rfl⟩⟩⟩

def extra (gl : ObjectId) (c : IntrinsicType.Claim) (v : V) (active : Bool) : Code S Unit :=
  if active then
    (operand gl c).bind fun now =>
      seq (ensure (decide (now = v))) (ensure (decide (now ≠ .primitive (.number .nan))))
  else .done ()

theorem extra_iff {active : Bool} :
    Runs sys (extra gl claim v active) h () t ↔
      (active = true → Operand h gl claim v ∧ v ≠ .primitive (.number .nan)) ∧ h = t := by
  cases active with
  | false =>
    constructor
    · intro ran
      cases ran
      exact ⟨fun bad => (by cases bad),rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | true =>
    rw [extra,ite_eq_left rfl,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,read,tail⟩
      obtain ⟨seen,rfl⟩ := operand_iff.mp read
      obtain ⟨_,comp,rest⟩ := seq_iff.mp tail
      obtain ⟨eq,rfl⟩ := ensure_iff.mp comp
      cases of_decide_eq_true eq
      obtain ⟨ok,state⟩ := ensure_iff.mp rest
      exact ⟨fun _ => ⟨seen,of_decide_eq_true ok⟩,state⟩
    · rintro ⟨ok,rfl⟩
      obtain ⟨hit,ne⟩ := ok rfl
      exact ⟨_,_,operand_iff.mpr ⟨hit,rfl⟩,seq_iff.mpr
        ⟨_,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩,ensure_iff.mpr ⟨decide_eq_true ne,rfl⟩⟩⟩

end JsProof.Test262.IntrinsicTypeComposition
