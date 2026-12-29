import Test262StackAccessRealm
import ObjectForInExact
import ObjectAssignOrdinary

/-!
A frame over the intrinsic graph is preserved by every fresh allocation in a sequence. The first stack descriptor is reached after one or two parent links. Changing a message text never adds an own stack key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

def fields (f : Family) : Object :=
  if f = .error then Realm.local_.prototype else Target.here.prototypeObject (.basic f)
def address (f : Family) := Target.here.proto (.basic f)
def constructor (f : Family) := Target.here.ctor (.basic f)
def object (f : Family) (s : Text) := ErrorRender.make (address f) (some s)
def data (s : Text) := Descriptor.data (text s) true false true
def message := varKey "message"
def group : List Family := [.error,.eval,.range,.reference,.syntaxError,.typeError,.uri]

theorem group_order : group.map ErrorIdentity.Kind.basic = ErrorIdentity.standard := rfl

structure Frame (h : Store) : Prop where
  live : ErrorIdentity.Live h
  old : ∀ i, i < start.nodes.length → isError h (.object i) = false
  size : start.nodes.length ≤ h.nodes.length
  keeps : ∀ i o, start.node i = some o → h.node i = some o

theorem initial : Frame start := ⟨fun _ hit => (by cases hit),fun _ _ => rfl,
  Nat.le_refl _,fun _ _ seen => seen⟩

theorem Frame.placed (ready : Frame h) (data : Bool) (o : Object) : Frame (place h data o).2 := by
  have le : start.nodes.length ≤ (h.nodes ++ [o]).length := by
    rw [List.length_append]
    exact Nat.le_trans ready.size (Nat.le_add_right _ _)
  exact ⟨ready.live.next data o,fun i prev =>
    (ErrorIdentity.old_brand _ _ _ (Nat.lt_of_lt_of_le prev ready.size)).trans (ready.old i prev),
    by cases data <;> exact le,fun _ _ n => ErrorIdentity.place_preserves _ _ (ready.keeps _ _ n)⟩

theorem Frame.root (ready : Frame h) : h.node 0 = some {} := ready.keeps _ _ rfl

theorem Frame.proto (ready : Frame h) (f : Family) : h.node (address f) = some (fields f) := by
  apply ready.keeps
  cases f <;> rfl

theorem Frame.function (ready : Frame h) (f : Family) (call : Calls (List ObjectId)) :
    Get call h (constructor f) ErrorIdentity.prototypeKey (.object (constructor f)) 1
      (.normal (.object (address f)),h) := by
  have atCtor : h.node (constructor f) = some (Target.here.functionObject (.basic f)) := by
    apply ready.keeps
    cases f <;> rfl
  exact ⟨_,.own atCtor rfl,.data⟩

theorem Frame.original (ready : Frame h) : StackAccess.Linked .local_ h :=
  ⟨ready.proto .error,rfl,ready.keeps _ _ rfl,ready.keeps _ _ rfl,ready.old _ (by decide)⟩

def depth (f : Family) := if f = .error then 2 else 3

theorem Frame.find (ready : Frame h) (f : Family) :
    Search h (address f) key (depth f-1) (some ⟨home,Realm.local_.desc⟩) := by
  have head : Search h home key 1 (some ⟨home,Realm.local_.desc⟩) :=
    .own ready.original.home ready.original.own
  cases f
  · exact head
  all_goals exact .parent (ready.proto _) rfl rfl head

theorem own (f : Family) (s : Text) :
    (object f s).own message = some (data s) ∧ (object f s).own key = none ∧
    (object f s).ownKeys = [message] := ⟨rfl,rfl,rfl⟩

structure Made (h : Store) (f : Family) (s : Text) (i : ObjectId) (u : Store) : Prop where
  proto : ∀ call, Get call h (constructor f) ErrorIdentity.prototypeKey (.object (constructor f)) 1
    (.normal (.object (address f)),h)
  birth : place h true (object f s) = (i,u)
  absent : h.node i = none
  frame : Frame u
  node : u.node i = some (object f s)
  marked : isError u (.object i) = true

theorem make (ready : Frame h) (f : Family) (s : Text) :
    Made h f s h.nodes.length (place h true (object f s)).2 :=
  ⟨ready.function f,rfl,h.allocate_fresh (object f s),ready.placed _ _,ErrorIdentity.place_node _ _ _,
    ready.live.fresh _ _⟩

theorem Made.lookup (ok : Made h f s i u) :
    Search u i key (depth f) (some ⟨home,Realm.local_.desc⟩) := by
  have found := ok.frame.find f
  have found' := Search.parent ok.node (own f s).2.1 (show (object f s).prototype = some (address f) from rfl) found
  have d : depth f-1+1 = depth f := by cases f <;> rfl
  rw [d] at found'
  exact found'

theorem home_names : ForIn.names Realm.local_.prototype = [ascii "constructor",ascii "stack"] := rfl

end JsProof.Test262.StackProbe
