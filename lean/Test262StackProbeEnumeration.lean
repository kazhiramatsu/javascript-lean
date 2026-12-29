import Test262StackProbeMemory

/-!
For-in starts on an instance and visits the prototype chain. Duplicate constructor is skipped on the native-error branch. Object.assign takes the own-key snapshot, checks message, performs no Get or Set, and returns its fresh target.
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

open JsProof.Objects.ForIn (Walk Cursor)

def keys (o : Object) := (ForIn.names o).filter fun k => (o.own (.string k)).any Descriptor.enumerable

theorem private_message (f : Family) (s : Text) :
    ForIn.names (object f s) = [ascii "message"] ∧ keys (object f s) = [] ∧
    (object f s).own key = none := ⟨rfl,rfl,rfl⟩

def Walks (h : Store) (i : ObjectId) (seen : List Text) :=
  Walk ForIn.still h ⟨some i,seen,none⟩ [] h

theorem up (h : Store) (seen : List Text) (node : h.node 0 = some {}) : Walks h 0 seen :=
  .skip (.parent rfl node rfl) (.done (.stop rfl))

def m := ascii "message"
def c := ascii "constructor"
def k := ascii "stack"

theorem k_fresh : k ∉ [c,m] := by
  intro yes
  rcases List.mem_cons.mp yes with bad|tail
  · cases bad
  rcases List.mem_cons.mp tail with bad|empty
  · cases bad
  · cases empty

theorem c_fresh : c ∉ [m] := by
  intro yes
  rcases List.mem_cons.mp yes with bad|empty
  · cases bad
  · cases empty

theorem Frame.homeWalk (ok : Frame h) : Walks h home [m] ∧ Walks h home [c,m] := by
  have n := ok.original.home
  have tail : Walk ForIn.still h ⟨some home,[c,m],some [k]⟩ [] h :=
    .skip (.hidden rfl n (k := k) (ks := []) rfl k_fresh rfl rfl)
      (.skip (.parent rfl n rfl) (up h _ ok.root))
  constructor
  · exact .skip (.hidden rfl n (k := c) (ks := [k]) rfl c_fresh rfl rfl) tail
  · exact .skip (.visited rfl n (k := c) (ks := [k]) rfl (.head _)) tail

theorem Frame.walk (ok : Frame h) (f : Family) : Walks h (address f) [m] := by
  have seen := ok.proto f
  cases f
  · exact ok.homeWalk.1
  all_goals
    unfold Walks
    refine .skip (.hidden rfl seen (k := c) (ks := []) rfl c_fresh rfl rfl) ?_
    exact .skip (.parent rfl seen rfl) ok.homeWalk.2

theorem Made.loop (ok : Made h f s i u) :
    Walk ForIn.still u (ForIn.start i) [] u :=
  .skip (.hidden rfl ok.node (k := m) (ks := []) rfl (fun b => by cases b) rfl rfl)
    (.skip (.parent rfl ok.node rfl) (ok.frame.walk f))

theorem Made.never (ok : Made h f s i u) (w : Walk ForIn.still u (ForIn.start i) xs t) :
    xs = [] ∧ t = u := w.deterministic ok.loop

def blank : Object := { prototype := some 0 }

def Copied (u : Store) (i : ObjectId) (s : Text) (t : Store) :=
  let j := u.nodes.length
  t = (place u false blank).2 ∧ t.node j = some blank ∧ blank.own key = none ∧
    ∀ call, Assign.Assigns (Assign.ordinary call) t (.object j) [.object i]
      ⟨.normal (.object j),t,[.keys i (.normal [message]),.own i message (.normal (some (data s)))]⟩

theorem copied {u : Store} (node : u.node i = some (object f s)) :
    Copied u i s (place u false blank).2 := by
  have after := ErrorIdentity.place_preserves false blank node
  refine ⟨rfl,ErrorIdentity.place_node _ _ _,rfl,?_⟩
  intro call
  have ks := Assign.ordinary_keys after call Assign.noBox
  have d := Assign.ordinary_own after call Assign.noBox message
  rw [(own f s).2.2] at ks
  rw [(own f s).1] at d
  apply Assign.assigns_iff.mp
  let t := (place u false blank).2
  change (Assign.Plan.run (Assign.ordinary call) t (Assign.Plan.step (.keys i) _)) = _
  rw [Assign.Plan.run]
  dsimp only [Assign.Request.invoke]
  rw [ks]
  change (Assign.Plan.run (Assign.ordinary call) t (Assign.Plan.step (.own i message) _)).map _ = _
  rw [Assign.Plan.run]
  dsimp only [Assign.Request.invoke]
  rw [d]
  rfl

end JsProof.Test262.StackProbe
