import FlowObjectLocaleMethod
import FlowClassDescriptorDefine
import FlowClassOrdinarySet

/-! Assigning a replacement method uses ordinary Set. Installing a
getter instead creates a closure and a fresh descriptor object, reads
the descriptor fields and applies DefineProperty. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open Flow.Linear (store_bind store_read store_write store_require effect_of_implements)
open Flow.OrdinaryAccess (set set_iff)
open Flow.DescriptorEffect (define define_iff)

def allocate (b : Body) : Code World Nat := .read fun h =>
  let (i,t) := closure h b
  .write t (.done i)

theorem allocate_eq (b h) : effect (allocate b) h = some (closure h b) := rfl

def install (id : Nat) : Code World Unit := .read fun h =>
  let (i,t) := h.allocate (blank.put (key "get") (.fresh (.object id)))
  .write t <|
    (define .object ⟨call,callable⟩ fire t.nodes.length (.object booleanId) stringKey (.object i)).bind
      fun
      | .normal (.object target) => require (decide (target = booleanId)) (.done ())
      | _ => .blocked "defineProperty did not return the target"

theorem installed (id : Nat) (h : World) :
    store (install id) h =
    (do
      let (i,t) := h.allocate (blank.put (key "get") (.fresh (.object id)))
      let (.normal (.object target),r) ← Objects.Properties.defineProperty .object ⟨call,callable⟩
        t t.nodes.length (.object booleanId) stringKey (.object i) | none
      guard (decide (target = booleanId))
      return r) := by
  unfold install
  rw [store_read]
  dsimp only
  rw [store_write,store_bind,effect_of_implements
    (define_iff (hooks:=⟨call,callable⟩) dispatches .object _ _ _ _)]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal v =>
    cases v with
    | object target =>
      dsimp only
      rw [store_require]
      rfl
    | _ => rfl
  | _ => rfl

def replace (v : V) : Code World Unit := .read fun h =>
  (set fire booleanId stringKey v (.object booleanId) h.nodes.length).bind fun
  | .normal true => .done ()
  | _ => .blocked "toString assignment rejected"

theorem replaced (v : V) (h : World) :
    store (replace v) h =
    (do
      let (.normal true,u) ← Objects.set call h booleanId stringKey v (.object booleanId)
        h.nodes.length | none
      return u) := by
  unfold replace
  rw [store_read,store_bind,effect_of_implements (set_iff dispatches _ _ _ _ _)]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal b => cases b <;> rfl
  | _ => rfl

def update : Patch → Code World Unit
  | .getter x => (allocate (.getter x)).bind install
  | .method => (allocate .method).bind fun id => replace (.object id)
  | .primitive v => replace v

theorem update_eq (x : Patch) (h : World) : store (update x) h = patch h x := by
  cases x with
  | getter x => rw [update,store_bind,allocate_eq]; exact installed _ _
  | method => rw [update,store_bind,allocate_eq]; exact replaced _ _
  | primitive => exact replaced _ _

end JsProof.Test262.ObjectLocaleComposition
