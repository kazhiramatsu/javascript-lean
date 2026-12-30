import Test262RegExpPrototypeForeignRealm

/-! PropertyDescriptor objects are realized freshly at each iteration.
The original intrinsic graph survives every descriptor and exception
allocation. The direct getter call uses its own realm, even when the
receiver belongs to the other one. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeForeign
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)

def Rooted (h : World) :=
  ∀ {i o}, start.node i = some o → h.node i = some o

theorem initial : Rooted start := fun hit => hit

variable {h t : World} {i : ObjectId}

theorem Rooted.extend (root : Rooted h) (obj : Object) :
    Rooted (h.allocate obj).2 :=
  fun hit => Heap.allocate_preserves (root hit) _

structure Borrowed (h : World) (r : Side) (k : Key) (i : ObjectId) (t : World) : Prop where
  descriptor : ∃ j, IntrinsicOwn.getOwnDescriptor h r.proto (r.atId 0) k =
    some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t (r.atId 0) j (RegExpDisplay.descriptor i) ∧
    Reads t j (key "get") (.object i)
  keeps : Rooted t
  methodCall : ∀ call, Get call t i (key "call") (.object i) 2 (.normal (.object (r.atId 2)),t)
  live : IntrinsicType.typeOf callable (.object i) = GeneratorMeta.str "function"

theorem borrow (root : Rooted h) (r : Side)
    (own : (surface r).own k = some (RegExpDisplay.descriptor i))
    (yes : callable i = true) (node : start.node i = some ⟨some (r.atId 1),true,[]⟩) :
    ∃ t, Borrowed h r k i t := by
  obtain ⟨j,t,returned,fresh⟩ := IntrinsicOwn.returned (root (prototype r).1) own (r.atId 0)
  have stable : Rooted t := fun hit => fresh.preserves (root hit)
  have methodNode : start.node (r.atId 1) =
      some ⟨some (r.atId 0),true,[(key "call",method r 2)]⟩ := by cases r <;> rfl
  refine ⟨t,⟨j,returned,fresh,fresh.read (f := .getter) rfl⟩,stable,?_,?_⟩
  · intro call
    exact ⟨_,.parent (stable node) rfl rfl
      (.own (stable methodNode) (d := method r 2) rfl),.data⟩
  · change (if callable i then GeneratorMeta.str "function" else _) = _
    exact ite_eq_left yes

theorem takeField (root : Rooted h) (r : Side) (f : Field) :
    ∃ t, Borrowed h r f.key (f.getter r) t :=
  borrow root r (role r f).1 (role r f).2.1 (role r f).2.2

theorem takeFlags (root : Rooted h) (r : Side) :
    ∃ t, Borrowed h r Strings.Protocol.flags (r.atId 7) t := by
  cases r <;> exact borrow root _ rfl rfl rfl

def applyGetter (showSource : Render) (r : Side) (v : Objects.Value) : Field → Objects.Completion Objects.Value
  | .flag f => RegExpFlags.has r.proto (fun _ => none) f v
  | .source => RegExpDisplay.source r.proto (fun _ => none) showSource v

def Field.defaultResult : Field → Objects.Value
  | .flag _ => .undef
  | .source => .primitive (.text RegExpDisplay.empty)

theorem own (showSource : Render) (r : Side) (f : Field) :
    applyGetter showSource r r.rx f = .normal f.defaultResult := by
  cases f with
  | flag f => exact RegExpFlags.has_prototype (f := f) (slot := fun _ => none) (prototype := r.proto) rfl
  | source => exact RegExpDisplay.prototype (slots := fun _ => none) (proto := r.proto) rfl showSource

theorem cross (showSource : Render) (f : Field) :
    applyGetter showSource .home Side.guest.rx f = .typeError := by
  have diff := (separate 4 4 (by decide)).symm
  cases f with
  | flag f => exact RegExpFlags.has_other (f := f) (slot := fun _ => none) rfl diff
  | source => exact RegExpDisplay.other (slots := fun _ => none) rfl diff showSource

def instanceOps : HasInstance.Ops State :=
  ⟨fun _ => callable,fun _ _ => none,fun _ _ _ => none,
   fun t j => get StringScripts.getter t j (key "prototype") (.object j) 1,HasInstance.ordinaryWalk⟩

def typeError : Object := ⟨some (Side.home.atId 6),true,[]⟩

theorem caught (root : Rooted h) :
    HasInstance.ResultOf instanceOps (h.allocate typeError).2 (.object (Side.home.atId 5))
      (.object (h.allocate typeError).1) (.normal true,(h.allocate typeError).2) := by
  let ctor := Object.mk (some (Side.home.atId 30)) true
    [(key "prototype",protoLink .home 6)]
  have node : start.node (Side.home.atId 5) = some ctor := rfl
  have read := IntrinsicOwn.reads ((root.extend typeError) node) (k := key "prototype")
      (v := .object (Side.home.atId 6)) (w := false) (e := false) (c := false) rfl
  refine ⟨_,get_iff.mp (read StringScripts.getter),HasInstance.Continued.walked ?_⟩
  change HasInstance.ordinaryWalk _ _ _ = _
  unfold HasInstance.ordinaryWalk Lineage.contains
  rw [Heap.node_allocate]
  change (Prototypes.walk _ _ _ (h.nodes ++ [typeError]).length).bind _ = _
  rw [List.length_append]
  rfl

end JsProof.Test262.RegExpPrototypeForeign
