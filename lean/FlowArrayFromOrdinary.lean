import FlowArrayFromPort
import FlowClassOrdinarySet
import FlowLinearOptional
import ObjectArrayFromWrites

/-! Array-like reads and ordinary targets. Defining a fresh data property
does not run an inherited setter. The final throwing length Set can do so. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.Assignment.Closing (Hooks)
open Linear (insist fetch)
open Test262.TypedIntrinsic (dispatch dispatches)

def lengthOf (hooks : Hooks S) (i : ObjectId) : Code (Heap S) (Objects.Completion Nat) :=
  ObjectEffect.next (TypedSequence.get hooks i lengthKey) fun v =>
    match v with
    | .primitive .undef | .primitive .null => .done (.normal 0)
    | .primitive (.number x) =>
      .done (.normal (Objects.ArraySearch.toLength (Objects.ArraySearch.truncate x)))
    | _ => .blocked "unsupported length conversion"

theorem length_effect (hooks : Hooks S) (i : ObjectId) (h : Heap S) :
    effect (lengthOf hooks i) h = ArrayFrom.lengthOf hooks h i := by
  rw [lengthOf,ObjectEffect.next,sequence,TypedSequence.get_effect,ArrayFrom.lengthOf]
  apply Linear.continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal v =>
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def ordinaryDefine (i k : Nat) (v : Objects.Value) : Code (Heap S) (Objects.Completion Unit) :=
  .read fun h => fetch (h.node i) fun o =>
    match Properties.define o (indexKey k) (.full (.fresh v)) with
    | none => .done .typeError
    | some after => .write (h.setNode i after) (.done (.normal ()))

theorem ordinary_define (i k : Nat) (v : Objects.Value) (h : Heap S) :
    effect (ordinaryDefine i k v) h = ArrayFrom.ordinaryDefine h i k v := by
  rw [ordinaryDefine,effect,ArrayFrom.ordinaryDefine]
  apply Linear.lookup_eq
  intro o
  cases Properties.define o (indexKey k) (.full (.fresh v)) <;> rfl

def ordinaryLength (hooks : Hooks S) (i n : Nat) : Code (Heap S) (Objects.Completion Unit) :=
  .read fun h =>
    ObjectEffect.next
      (OrdinaryAccess.strict (dispatch hooks.call) i lengthKey (ArrayFrom.index n)
        (.object i) h.nodes.length) fun _ => .done (.normal ())

theorem ordinary_length (hooks : Hooks S) (i n : Nat) (h : Heap S) :
    effect (ordinaryLength hooks i n) h = ArrayFrom.ordinaryLength hooks h i n := by
  rw [ordinaryLength,effect,ObjectEffect.next,sequence,
    Linear.effect_of_implements (OrdinaryAccess.strict_iff (dispatches hooks.call) _ _ _ _ _) h,
    ArrayFrom.ordinaryLength]
  apply Linear.continue_eq
  rintro ⟨result,t⟩
  cases result <;> rfl

theorem installed {i k : Nat} {v : Objects.Value} {o : Objects.Object}
    (found : h.node i = some o)
    (ok : Runs machine (ordinaryDefine i k v) h (.normal ()) t) :
    ∃ after, Properties.Applied o (indexKey k) (.full (.fresh v)) after ∧
      t = h.setNode i after ∧ t.node i = some after := by
  rw [Linear.runs_iff,ordinary_define] at ok
  exact ArrayFrom.installed found ok

end JsProof.Flow.FromPlan
