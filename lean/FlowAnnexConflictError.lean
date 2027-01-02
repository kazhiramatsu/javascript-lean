import FlowAnnexConflictResolve

/-!
Check the actual ReferenceError prototype against the intrinsic
prototype selected from this realm. Ordinary Get and prototype
traversal may fail separately. The callee has no mutating getters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexConflictComposition
open Objects Objects.Compound Flow.Linear AnnexConflict
open Values (Text)
open AnnexEval (State V Home Form)
open GeneratorMeta (ascii key)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {site : Site} {form : Form}
   {s t : State} {home : Home} {text : Text} {strict : Bool}


variable {h : TryCatch.World}

theorem absent_iff :
    Trace absent h () h ↔
      Env.resolve testContext h TryCatch.scopes = some (.normal none,h) := by
  rw [Trace,trace_iff,absent,sequence,implementation_eq (resolution ..)]
  cases Env.resolve testContext h TryCatch.scopes with
  | none => exact ⟨(fun x => nomatch x),fun x => nomatch x⟩
  | some pair =>
    obtain ⟨c,u⟩ := pair
    cases c with
    | normal ptr => cases ptr <;> constructor <;> intro hit <;> cases hit <;> rfl
    | _ => constructor <;> intro hit <;> cases hit

theorem raises (missing : Trace absent h () h) : Trace raised h () h := by
  have resolved : Trace (resolve testContext TryCatch.scopes) h (.normal none) h :=
    Flow.VM.execution_iff.mpr ((resolution ..).mpr (absent_iff.mp missing))
  exact bind_iff.mpr ⟨.throwValue (.object 5),h,(throws resolved).mpr rfl,.refl⟩

def property (i : ObjectId) (name : String) : Code TryCatch.World V :=
  .read fun h =>
    (isolate h (AnnexIteration.read TryCatch.calls i (TryCatch.key name) (.object i)
      h.nodes.length)).bind fun
      | (.normal v,_) => .done v
      | _ => .blocked "abrupt property observation"

theorem property_eq (h : TryCatch.World) (i : ObjectId) (name : String) :
    effect (property i name) h =
      (TryCatch.property h (.object i) name).map fun v => (v,h) := by
  rw [property,effect,sequence,isolate_eq,AnnexIteration.read_eq,TryCatch.property]
  cases Objects.get TryCatch.calls h i (TryCatch.key name) (.object i) h.nodes.length with
  | none => rfl
  | some result => cases result with | mk c u => cases c <;> rfl

def walk (target : ObjectId) : Option ObjectId → Nat → Code TryCatch.World Bool
  | none,_ => .done false
  | some _,0 => .blocked "missing prototype"
  | some i,n+1 =>
    if i = target then .done true
    else .read fun h => fetch (h.node i) fun o => walk target o.prototype n

theorem walk_eq (h : TryCatch.World) (target : ObjectId) (proto : Option ObjectId) (n : Nat) :
    effect (walk target proto n) h = (Prototypes.walk h target proto n).map fun b => (b,h) := by
  induction n generalizing proto with
  | zero => cases proto <;> rfl
  | succ n ih =>
    cases proto with
    | none => rfl
    | some i =>
      rw [walk,Prototypes.walk]
      split
      · rfl
      · rw [effect]
        cases h.node i with
        | none => rfl
        | some o => exact ih o.prototype

def isReference (id : ObjectId) : Code TryCatch.World Bool :=
  (property 11 "prototype").bind fun
    | .object target =>
      .read fun h => fetch (h.node id) fun o => walk target o.prototype h.nodes.length
    | _ => .blocked "expected an object prototype"

theorem reference_eq (h : TryCatch.World) (i : ObjectId) :
    effect (isReference i) h = (TryCatch.referenceCheck h (.object i)).map fun b => (b,h) := by
  rw [isReference,sequence,property_eq,TryCatch.referenceCheck]
  cases TryCatch.property h (.object 11) "prototype" with
  | none => rfl
  | some v =>
    cases v with
    | object target =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [effect]
      cases h.node i with
      | none => rfl
      | some o => exact walk_eq h target o.prototype h.nodes.length
    | _ => rfl

theorem reference_iff {i : ObjectId} :
    Trace (isReference i) h true h ↔ TryCatch.referenceCheck h (.object i) = some true := by
  rw [Trace,trace_iff,reference_eq]
  cases TryCatch.referenceCheck h (.object i) with
  | none => exact ⟨(fun x => nomatch x),fun x => nomatch x⟩
  | some b => cases b <;> constructor <;> intro x <;> cases x <;> rfl

end JsProof.Test262.AnnexConflictComposition
