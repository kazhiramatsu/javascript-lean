import ObjectErrorText
import ObjectTag
import ObjectDescriptor
import Test262GlobalVisibilityStart

/-!
An ordinary instance carries its own ErrorData slot. Plain objects and the intrinsic prototype do not. The model uses ObjectErrorText and ObjectTag with the same ordinary heap. Number and object conversions are outside the text-only input fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

abbrev V := Objects.Value
abbrev Store := Heap (List ObjectId)
def text (s : Text) : V := .primitive (.text s)

def objectPrototype : Object :=
  ({} : Object).put toStringKey (.data (.object 3) true false true)

def errorPrototype : Object := {
  prototype := some 0
  properties := [
    (nameKey,.data (text defaultName) true false true),
    (messageKey,.data (text []) true false true),
    (toStringKey,.data (.object 2) true false true)] }

def errorConstructor : Object :=
  ({} : Object).put (varKey "prototype") (.data (.object 1) false false false)

def initial : Store := ⟨[objectPrototype,errorPrototype,{},{},errorConstructor],[]⟩

def make (proto : ObjectId) (message : Option Text) : Object :=
  { prototype := some proto, properties := match message with
    | none => []
    | some m => [(messageKey,.data (text m) true false true)] }

def allocate (h : Store) (message : Option Text) : ObjectId × Store :=
  let (i,t) := h.allocate (make 1 message)
  (i,{t with extra := i :: h.extra})

def create (call : Calls (List ObjectId)) (h : Store) (construct : Bool)
    (message : Option Text) : Option (ObjectId × Store) := do
  let newTarget := if construct then some 4 else none
  let ctor := newTarget.getD 4
  let (.normal (.object prototype),t) ← Objects.get call h ctor (varKey "prototype") (.object ctor) 1 | none
  let (i,u) := t.allocate (make prototype message)
  return (i,{u with extra := i :: t.extra})

def ownsData (h : Store) (id : ObjectId) := h.extra.any (fun i => decide (id = i))

theorem same_allocation {h : Store} (ctor : h.node 4 = some errorConstructor)
    (call : Calls (List ObjectId)) (message : Option Text) (construct : Bool) :
    create call h construct message = some (allocate h message) := by
  have result : Get call h 4 (varKey "prototype") (.object 4) 1 (.normal (.object 1),h) :=
    ⟨_,.own ctor (Object.own_put _ _ _),.data⟩
  have resolved : (if construct then some 4 else none).getD 4 = (4 : ObjectId) := by
    cases construct <;> rfl
  unfold create
  dsimp only
  rw [resolved,get_iff.mp result]
  rfl

theorem created (h : Store) (message : Option Text) :
    let (i,t) := allocate h message
    h.node i = none ∧ t.node i = some (make 1 message) ∧ ownsData t i = true ∧
    ∀ j o, h.node j = some o → t.node j = some o := by
  refine ⟨h.allocate_fresh (make 1 message),h.node_allocate (make 1 message),?_,fun _ _ seen => Heap.allocate_preserves seen (make 1 message)⟩
  change (decide (h.nodes.length = h.nodes.length) || _) = true
  rw [decide_eq_true rfl]
  rfl

def tags (call : Calls (List ObjectId)) : Tagging.Operations (List ObjectId) where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots h i := {errorData := ownsData h i}
  get h i k v := Objects.get call h i k v h.nodes.length

def noGetters : Calls (List ObjectId) := fun _ _ _ h => (.typeError,h)

def ops (call : Calls S) : Strings.Ops S where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  conversion := {
    get h i k := Objects.get call h i k (.object i) h.nodes.length
    callable _ _ := false
    call _ _ _ _ := none }
  toPrimitive := 1
  isRegExp _ _ := none

theorem text_field {ops : Strings.Ops S} {call : Calls S} {h : Heap S}
    (read : Get call h i k (.object i) h.nodes.length (.normal (text s),h))
    (valid : Strings.allowed s = true) :
    ErrorText.ReadField ops call h i k fallback (.normal s,h) := by
  refine .converted read (by intro bad;cases bad) (.value (x:=text s) ?_ ?_)
  · exact Conversion.Exotic.run_iff.mp rfl
  · change (some s).bind (fun r => if Strings.allowed r then some (Objects.Completion.normal r) else none) = _
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    rw [valid]
    rfl

def well (name message : Text) : Bool :=
  Strings.allowed name && Strings.allowed message && Strings.allowed (join name message)

def reaches (s : Option Text) (fallback : Text) := s.getD fallback

theorem joined {ops : Strings.Ops S} {call : Calls S} {h : Heap S}
    (fields : ErrorText.ReadField ops call h i nameKey defaultName (.normal n,h) ∧
      ErrorText.ReadField ops call h i messageKey [] (.normal m,h))
    (length : Strings.allowed (join n m) = true) :
    ErrorText.invoke ops call h (.object i) = some (.normal (text (join n m)),h) :=
  ErrorText.invoke_iff.mpr (.normal fields.1 (.normal fields.2 (Strings.allowed_iff.mp length)))

end JsProof.Test262.ErrorRender
