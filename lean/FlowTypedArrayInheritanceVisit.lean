import FlowTypedArrayInheritanceAlias

/-!
The projected lookup is read-only. It stops at an own field, or
follows the prototype link once. On a parent hit, any requested method
comparison runs before the hasOwnProperty assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayInheritanceComposition
open Objects TypedArrays TypedArrayFamily TypedArrayInheritance Flow.Linear
open TypedArrayProperties (propertyKey)
open DataViewFlow (Trace)
variable {kind : Element} {s r : Side} {key : TypedArrayBrands.Member} {cb : Callback}
  {d : Descriptor} {alias : Option Subject} {f : Features} {enabled : Bool} {family : Family}
  {pr : TypedArrayInheritance.Program} {strict : Bool}


def inspect (kind : Element) (a : Subject) (alias : Option Subject) : Code Unit Unit :=
  let h := projection kind a.side a.key
  let k := propertyKey a.key
  fetch (h.node (address a.side kind)) fun holder =>
    match holder.own k with
    | some _ => Flow.Linear.require (alias = none) (.done ())
    | none => fetch holder.prototype fun parent =>
        fetch (h.node parent) fun target =>
        fetch (target.own k) fun d =>
        compare kind d alias

theorem inspect_iff {a : Subject} :
    Trace (inspect kind a alias) () () () ↔
      match field a.side a.key with
      | some _ => alias = none
      | none => ∃ d, shared a.side a.key = some d ∧ Identity d alias := by
  rw [inspect]
  dsimp only
  rw [holder_node,fetch,own_key,own]
  cases field a.side a.key with
  | some f =>
    change Trace (Flow.Linear.require (alias = none) (.done ())) () () () ↔ alias = none
    rw [Trace,Flow.VM.execution_iff,require_iff]
    exact and_iff_left .done
  | none =>
    dsimp only [Option.map]
    rw [prototype_link,fetch,parent_node,fetch,shared_key]
    cases shared a.side a.key with
    | none =>
      constructor
      · intro invalid; cases Flow.VM.execution_iff.mp invalid
      · rintro ⟨_,bad,_⟩; cases bad
    | some d =>
      constructor
      · intro run; exact ⟨_,rfl,compare_iff.mp run⟩
      · rintro ⟨_,eq,good⟩; cases eq; exact compare_iff.mpr good

def callback (cb : Callback) (kind : Element) : Code Unit Unit :=
  (inspect kind cb.subject cb.identity).bind fun _ => owns kind cb.subject cb.present

theorem split :
    Trace (callback cb kind) () () () ↔
      Trace (inspect kind cb.subject cb.identity) () () () ∧
      Trace (owns kind cb.subject cb.present) () () () := by
  rw [Trace,callback,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff,
    Trace,Flow.VM.execution_iff]
  exact ⟨fun ⟨⟨⟩,⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),(),a,b⟩⟩

theorem callback_iff :
    Trace (callback cb kind) () () () ↔ Selected cb := by
  rw [split,inspect_iff,owns_iff]
  constructor
  · obtain ⟨a,b,rhs⟩ := cb
    dsimp only
    cases entry : field a.side a.key with
    | none =>
      rintro ⟨⟨d,found,eq⟩,rfl⟩
      exact .parent entry found eq
    | some f =>
      rintro ⟨rfl,rfl⟩
      exact .own entry
  · intro ok
    cases ok with
    | own hit => dsimp only; rw [hit]; exact ⟨rfl,rfl⟩
    | parent miss found eq => dsimp only; rw [miss]; exact ⟨⟨_,found,eq⟩,rfl⟩

end JsProof.Test262.TypedArrayInheritanceComposition
