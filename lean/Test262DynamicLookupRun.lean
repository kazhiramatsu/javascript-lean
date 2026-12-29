import Test262DynamicLookupSteps

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open Objects
open DescriptorScripts (V)
open BoundInvocation (key)

inductive FailsCondition (h : World) (k : String) (expected : Values.Text)
    (name field : String) : Prop where
  | short :
    Get inert h globalId (key k) (.object globalId) 1
      (.normal (.primitive (.text expected)),h) → FailsCondition h k expected name field
  | right :
    Get inert h globalId (key k) (.object globalId) 1 (.normal v,h) →
    v ≠ .primitive (.text expected) →
    Get inert h globalId (key name) (.object globalId) 1 (.normal (.object i),h) →
    Get inert h i (key field) (.object i) 1 (.normal w,h) →
    w ≠ .undef → FailsCondition h k expected name field

theorem fails {h k expected name field t}
    (ok : unlessUndefined h k expected name field = some t) :
    t = h ∧ FailsCondition h k expected name field := by
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  · next same =>
    cases rest
    cases (Properties.same_iff _ _).mp same
    exact ⟨rfl,.short (accessed read)⟩
  · next different =>
    obtain ⟨slot,hit,next⟩ := Assign.bind_some_iff.mp rest
    cases slot with
    | none => cases next
    | some r =>
      cases r with
      | object i =>
        obtain ⟨w,seen,last⟩ := Assign.bind_some_iff.mp next
        obtain ⟨other,done⟩ := DescriptorScripts.guard_then.mp last
        cases done
        rw [Bool.not_eq_true'] at other
        refine ⟨rfl,.right (accessed read) (fun eq => different ((Properties.same_iff _ _).mpr eq))
          (found hit) (accessed seen) ?_⟩
        intro eq
        have equal := (Properties.same_iff _ _).mpr eq
        rw [other] at equal; cases equal
      | _ => cases next

def Completed (h : World) (s : Statement) (t : World) : Prop :=
  match s with
  | .variable name e => ∃ v u, Produced h e v u ∧ assignVar u name v = some t
  | .property x d => Set inert h globalId (key x) (.primitive d) (.object globalId)
      1 (.normal true,t)
  | .same e d => Produced h e (.primitive d) t
  | .catches x => ∃ e u, Called h x (.throwValue e,u) ∧
      Get inert u refError FunctionInstance.hook (.object refError) 2
        (.normal (.object FunctionInstance.method),u) ∧
      HasInstance.ResultOf errorOps u (.object refError) e (.normal true,t)
  | .unless k v name field => t = h ∧ FailsCondition h k v name field

theorem completed {h s t} (ok : step h s = some t) : Completed h s t := by
  cases s with
  | «variable» name e =>
    obtain ⟨⟨v,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    exact ⟨v,u,calculate_iff.mp made,rest⟩
  | property x d => exact property_iff.mp ok
  | same e d =>
    obtain ⟨⟨v,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨yes,endEq⟩ := DescriptorScripts.guard_then.mp rest
    cases (Properties.same_iff _ _).mp yes
    cases endEq
    exact calculate_iff.mp made
  | catches x =>
    obtain ⟨⟨q,u⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
    cases q with
    | throwValue e => exact ⟨e,u,call_iff.mp called,caught_iff.mp rest⟩
    | _ => cases rest
  | «unless» => exact fails ok

abbrev Program := List Statement

def hoist (h : World) : Program → Option World
  | [] => some h
  | .variable name _ :: xs => do hoist (← declare h name) xs
  | _ :: xs => hoist h xs

def execute (h : World) : Program → Option World
  | [] => some h
  | s :: xs => do execute (← step h s) xs

inductive Steps : World → Program → World → Prop where
  | nil : Steps h [] h
  | cons : Completed h s u → Steps u tail t → Steps h (s :: tail) t

theorem executed {h p t} (ok : execute h p = some t) : Steps h p t := by
  induction p generalizing h with
  | nil => cases ok; exact .nil
  | cons s xs ih =>
    obtain ⟨_,made,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (completed made) (ih rest)

def check (p : Program) := ((hoist initial p).bind (fun h => execute h p)).isSome

def Verified (p : Program) : Prop :=
  ∃ h t, hoist initial p = some h ∧ Steps h p t

theorem verified {p : Program} (accepted : check p = true) : Verified p := by
  unfold check at accepted
  cases start : hoist initial p with
  | none => rw [start] at accepted; cases accepted
  | some h =>
    rw [start] at accepted
    change (execute h p).isSome = true at accepted
    cases result : execute h p with
    | none => rw [result] at accepted; cases accepted
    | some t => exact ⟨h,t,start,executed result⟩

end JsProof.Test262.DynamicLookup
