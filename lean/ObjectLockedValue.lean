import ObjectDefineProperty
import ObjectDelete

/-!
Reflect.defineProperty with writable and configurable both false.
The request may fail normally. Every accepted request installs a fixed
data property. Subsequent ordinary definitions, successful deletions,
prototype changes and unrelated effects cannot change the value.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.LockedValue
open JsProof.Objects.Properties

def request : Fields := {writable := some false,configurable := some false}

def literal : Object :=
  let f := Descriptor.fresh (.primitive (.flag false))
  (({} : Object).put Field.writable.key f).put Field.configurable.key f

def world (o : Object) : Heap Unit := ⟨[o,literal],()⟩
def hooks : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ _ => false⟩

theorem converted (o : Object) :
    toDescriptor hooks (world o) 1 (.object 1) = some (.normal request,world o) := rfl

inductive Revised (o : Object) (k : Key) : Bool → Object → Prop where
  | refused : (¬ ∃ after, Applied o k request after) → Revised o k false o
  | applied : Applied o k request after → Revised o k true after

variable {o t : Object} {k : Key} {b e : Bool} {v : Value}

def Result (b : Bool) (t : Object) : Outcome Unit Value :=
  (.normal (.primitive (.flag b)),world t)

theorem total (o : Object) (k : Key) : ∃ b t, Revised o k b t := by
  cases ok : define o k request with
  | none => exact ⟨false,o,.refused (rejected_iff.mp ok)⟩
  | some next => exact ⟨true,next,.applied (define_iff.mp ok)⟩

theorem Revised.run (r : Revised o k b t) :
    defineProperty .reflect hooks (world o) 1 (.object 0) k (.object 1) = some (Result b t) := by
  rw [after_conversion (converted o)]
  apply applyOne_iff.mpr
  cases r with
  | refused bad => exact .reject rfl bad
  | applied done => exact .write rfl done

theorem Revised.at_target {S : Type} {h : Heap S} {i : ObjectId}
    (r : Revised o k b t) (node : h.node i = some o) :
    ∃ after, applyOne .reflect h i k request =
        some (.normal (.primitive (.flag b)),after) ∧
      after.node i = some t ∧ ∀ j, j ≠ i → after.node j = h.node j := by
  cases r with
  | refused bad =>
    exact ⟨h,applyOne_iff.mpr (.reject node bad),node,fun _ _ => rfl⟩
  | applied done =>
    exact ⟨h.setNode i t,applyOne_iff.mpr (.write node done),Heap.node_setNode node t,
      fun _ ne => Heap.node_setNode_other h ne t⟩

theorem Revised.locked (ok : Revised o k true t) :
    ∃ value enumerable, t.own k = some (.data value false enumerable false) := by
  cases ok with
  | applied step =>
    obtain ⟨next,⟨_,allowed⟩,seen⟩ := step.result
    cases old : o.own k with
    | none =>
      rw [old] at allowed
      rw [← allowed.2] at seen
      exact ⟨.undef,false,seen⟩
    | some current =>
      rw [old] at allowed
      rw [← allowed.2] at seen
      cases current with
      | data value _ enumerable _ => exact ⟨value,enumerable,seen⟩
      | accessor _ _ enumerable _ => exact ⟨.undef,enumerable,seen⟩

inductive Changes : Object → Object → Prop where
  | same {a} : Changes a a
  | define {a k d b} : Applied a k d b → Changes a b
  | erase {a k d} : a.own k = some d → d.configurable = true → Changes a (a.erase k)
  | frame {a b : Object} : (∀ name, b.own name = a.own name) → Changes a b
  | more {a b c} : Changes a b → Changes b c → Changes a c

theorem Changes.protected_value (effects : Changes o t)
    (before : o.own k = some (.data v false e false)) :
    t.own k = some (.data v false e false) := by
  induction effects with
  | same => exact before
  | @define a key d b step =>
    by_cases eq : k = key
    · subst key
      rw [preserves_frozen before step]
      exact before
    · rw [step.frame.2.2 k eq]
      exact before
  | @erase a key d present configurable =>
    have diff : k ≠ key := by
      intro eq
      subst key
      rw [before] at present
      cases present
      cases configurable
    rw [Object.own_erase_other _ diff]
    exact before
  | frame keeps => rw [keeps]; exact before
  | more _ _ ih next => exact next (ih before)

theorem no_delete {S : Type} {h : Heap S} {id} (node : h.node id = some o)
    (hit : o.own k = some (.data v false e false)) :
    Deletion.Removed h id k (.normal false,h) := .locked node hit rfl

end JsProof.Objects.LockedValue
