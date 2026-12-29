import Test262DateAppearanceRealm

/-!
The tag comes from [[DateValue]], including an invalid time. Neither
prototype checks nor typeof depend on the numeric value. Each observed
method and accessor lookup uses the heap produced by the constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateAppearance
open Objects Objects.Dates
open GeneratorMeta (V key str)
open IntrinsicOwn (Reads)
open DateRealm (Holds)

variable {S : Type} {w : World S} {swapped : Bool} {i : ObjectId} {e : Epoch}

def inert : Calls S := fun _ _ _ h => (.typeError,h)

def boxes (S) : Boxing.Realm S := ⟨5,fun _ => none,fun s _ _ => s⟩

def tagging (w : World S) : Tagging.Operations S :=
  ⟨boxes S,⟨fun _ _ => false,fun _ _ => .ordinary⟩,
    fun _ j => {dateValue := (w.internal j).isSome, callable := callable j},
    fun h j k v => get inert h j k v 3⟩

theorem described (pre : Ready swapped w) (obj : Holds realm w i e)
    (plain : callable i = false) :
    Tagging.Describes (tagging w) w.heap (.object i)
      (.normal (str "[object Date]"),w.heap) := by
  have seen : Get inert w.heap i Tagging.tagKey (.object i) 3 (.normal .undef,w.heap) :=
    ⟨none,Search.parent obj.node rfl rfl (.parent pre.proto rfl rfl
      (.missing pre.obj rfl rfl)),.absent⟩
  have desc : Tagging.Describes (tagging w) w.heap (.object i)
      (.normal (Tagging.surround (Tagging.builtin false ((tagging w).slots w.heap i))),w.heap) :=
    .read (i := i) (isArray := false) (observed := (.normal .undef,w.heap))
      rfl (.ordinary obj.node rfl rfl) (get_iff.mp seen)
  dsimp only [tagging] at desc
  rw [obj.slot,plain] at desc
  exact desc

theorem inherits (obj : Holds realm w i e) :
    Lineage.isPrototypeOf (boxes S) w.heap (.object 1) (.object i) =
      some (.normal true,w.heap) := by
  apply (Lineage.object_test (boxes S) (b := true) (i := i) (j := 1) (h := w.heap) ?_).1
  rw [Lineage.contains,obj.node,Option.bind_some]
  change Prototypes.walk w.heap 1 (some 1) w.heap.nodes.length = some true
  cases len : w.heap.nodes.length with
  | zero =>
    have h := Heap.node_lt obj.node
    rw [len] at h
    exact (Nat.not_lt_zero _ h).elim
  | succ n => rfl

structure Visible (swapped : Bool) (w : World S) (i : ObjectId) : Prop where
  kind : IntrinsicType.typeOf callable (.object i) = str "object"
  defined : (Objects.Value.object i) ≠ .undef
  ctor : ∀ c, Get c w.heap i (key "constructor") (.object i) 2 (.normal (.object 0),w.heap)
  proto : Reads w.heap 0 (key "prototype") (.object 1)
  parentKind : IntrinsicType.typeOf callable (.object 1) = str "object"
  parentMethod : ∀ c, Get c w.heap 1 (key "isPrototypeOf") (.object 1) 2 (.normal (.object 6),w.heap)
  isPrototypeOf : Lineage.isPrototypeOf (boxes S) w.heap (.object 1) (.object i) =
    some (.normal true,w.heap)
  objectMethod : Reads w.heap 7 (key "prototype") (.object 5) ∧
    Reads w.heap 5 (key "toString") (.object 8)
  call : ∀ c, Get c w.heap 8 (key "call") (.object 8) 2 (.normal (.object 4),w.heap)
  borrowed : swapped = true → ∀ c,
    Get c w.heap i (key "toString") (.object i) 2 (.normal (.object 8),w.heap)
  tag : Tagging.Describes (tagging w) w.heap (.object i)
    (.normal (str "[object Date]"),w.heap)

theorem visible (pre : Ready swapped w) (obj : Holds realm w i e)
    (plain : callable i = false) : Visible swapped w i := by
  refine ⟨?_,(by intro h; cases h),?_,pre.prototype,rfl,?_,inherits obj,⟨?_,?_⟩,?_,?_,
    described pre obj plain⟩
  · rw [IntrinsicType.typeOf,plain]; rfl
  · exact fun _ => ⟨_,Search.parent obj.node rfl rfl (.own pre.proto rfl),.data⟩
  · exact fun _ => ⟨_,Search.parent pre.proto rfl rfl (.own pre.obj rfl),.data⟩
  · exact fun _ => ⟨_,Search.own pre.constructorObject rfl,.data⟩
  · exact fun _ => ⟨_,Search.own pre.obj rfl,.data⟩
  · exact fun _ => ⟨_,Search.parent pre.text rfl rfl (.own pre.func rfl),.data⟩
  · intro used _
    cases used
    exact ⟨_,Search.parent obj.node rfl rfl (.own pre.proto rfl),.data⟩

end JsProof.Test262.DateAppearance
