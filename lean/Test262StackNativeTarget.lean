import Test262StackNativeMake
import ObjectArgumentOrdinary
import ObjectReflectConstruct

/-!
The custom function is constructed once, then reused across the reflected calls. Reflect.construct collects its single message from the fresh argument array and selects the supplied newTarget's prototype. The slot is installed by the actual intrinsic error constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open Objects.FunctionDispatch.Effects (ordinary Collected measured_number own_read)

def custom := start.nodes.length
def p := custom+1

def fn : Object :=
  {prototype := some 1, properties := [(prototypeKey,.data (.object p) true false false)]}
def outside : Object :=
  {prototype := some 0, properties := [(ErrorIdentity.constructorKey,.data (.object custom) true false true)]}

def declared := (place (place start false fn).2 false outside).2

structure Foreign (h : Store) : Prop where
  frame : Frame h
  ctor : h.node custom = some fn
  proto : h.node p = some outside

theorem declared_ready : Foreign declared := ⟨(initial.placed _ _).placed _ _,rfl,rfl⟩

theorem Foreign.add (ok : Foreign h) (b : Bool) (o : Object) : Foreign (place h b o).2 :=
  ⟨ok.frame.placed _ _,ErrorIdentity.place_preserves _ _ ok.ctor,
   ErrorIdentity.place_preserves _ _ ok.proto⟩

def ops := ordinary unused (ErrorRender.ops unused)

theorem collect {u : Store} (item : u.node j = some (array (text s))) :
    Collected ops u j 1 [text s] u := by
  have size : Get unused u j Assign.lengthKey (.object j) 1
      (.normal (.primitive (.number (.ofNat 1))),u) := ⟨_,.own item rfl,.data⟩
  have first : Get unused u j (Assign.indexKey 0) (.object j) 1 (.normal (text s),u) :=
    ⟨_,.own item rfl,.data⟩
  exact ⟨1,u,measured_number size,Nat.le_refl _,.next (own_read first) .done⟩

def allowed (f : Family) (_ : Store) (i : ObjectId) :=
  decide (i = StackProbe.constructor f ∨ i = custom)

def build (f : Family) : BoundForward.Build (List ObjectId) := fun h id xs ctor => do
  guard (id = StackProbe.constructor f)
  let [.primitive (.text s)] := xs | none
  let (.normal (.object base),t) ← Objects.get unused h ctor prototypeKey (.object ctor) 1 | none
  return (.normal t.nodes.length,(place t true (ErrorRender.make base (some s))).2)

def redirect (h : Store) (f : Family) (a : ObjectId) :=
  Reflection.Construct.run (allowed f) ops 1 (build f) h (.object (StackProbe.constructor f))
    (.object a) (some (.object custom))

def result (s : Text) := ErrorRender.make p (some s)

theorem reflected (ok : Foreign h) (f : Family) (item : h.node j = some (array (text s))) :
    redirect h f j =
      some (.normal (.object h.nodes.length),(place h true (result s)).2) := by
  have enable : Reflection.Construct.select (allowed f) h (.object (StackProbe.constructor f))
      (some (.object custom)) = some (StackProbe.constructor f,custom) := by
    cases f <;> rfl
  have yes : Get unused h custom prototypeKey (.object custom) 1 (.normal (.object p),h) :=
    ⟨_,.own ok.ctor rfl,.data⟩
  rw [redirect,Reflection.Construct.collected enable (collect item)]
  change (build f h (StackProbe.constructor f) [text s] custom).map _ = _
  have same : (guard (StackProbe.constructor f = StackProbe.constructor f) : Option Unit) =
      some () := by cases f <;> rfl
  unfold build
  rw [same]
  change (((Objects.get unused h custom prototypeKey (.object custom) 1).bind _) :
    Option (Outcome (List ObjectId) ObjectId)).map _ = _
  rw [get_iff.mp yes]
  rfl

def withArg (h : Store) (s : Text) := (place h false (array (text s))).2

def Reflected (h t : Store) (f : Family) (s : Text) :=
  let u := withArg h s
  let i := u.nodes.length
  Foreign h ∧ Collected ops u h.nodes.length 1 [text s] u ∧
    redirect u f h.nodes.length = some (.normal (.object i),t) ∧
    Lineage.direct t i = some (.normal (.object p),t) ∧
    (∀ r, getStack r t (.object i) = (.normal (text (r t i)),t) ∧
      Get (callbacks r) t i key (.object i) 3 (.normal .undef,t)) ∧ Foreign t

theorem reflectChecks (ok : Foreign h) (f : Family) (s : Text) :
    Reflected h (place (withArg h s) true (result s)).2 f s := by
  let u := withArg h s
  have middle : Foreign u := ok.add false _
  have arg : u.node h.nodes.length = some (array (text s)) := ErrorIdentity.place_node _ _ _
  have last := middle.add true (result s)
  have made := ErrorIdentity.place_node u true (result s)
  have marked := middle.frame.live.fresh true (result s)
  exact ⟨ok,collect arg,reflected middle f arg,Lineage.direct_iff.mpr ⟨_,made,rfl⟩,
    fun _ => ⟨hasString marked _,⟨none,.parent made rfl rfl (.parent last.proto rfl rfl
      (.missing last.frame.root rfl rfl)),.absent⟩⟩,last⟩

end JsProof.Test262.StackNative
