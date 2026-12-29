import Test262ErrorAbruptMessage

/-!
Ordinary Error and NativeError calls obtain the intrinsic prototype and allocate before message coercion. A generic Error.prototype.toString receiver instead reads name first. Each failure leaves an allocated object, even when the call did not return it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)

structure Realm (h : Store) : Prop where
  root : h.node 0 = some {}
  fuel : 2 ≤ h.nodes.length
  ctor : ∀ f : Family, h.node f.ctor = some f.constructorObject

theorem start : Realm ErrorFamily.initial := ⟨rfl,by decide,fun f => by cases f <;> rfl⟩

theorem Realm.alloc {h : Store} (ok : Realm h) (o : Object) :
    Realm (h.allocate o).2 := by
  refine ⟨Heap.allocate_preserves ok.root o,?_,fun f => Heap.allocate_preserves (ok.ctor f) o⟩
  change 2 ≤ (h.nodes ++ [o]).length
  rw [List.length_append]
  exact Nat.le_trans ok.fuel (Nat.le_add_right _ _)

inductive Bad where
  | symbol | blocked (reverse : Bool)
  deriving Repr, Lean.ToExpr

def Bad.argument (h : Store) : Bad → V × Store
  | .symbol => (.symbol (h.nodes.length + 1),h)
  | .blocked reverse =>
    let (i,t) := h.allocate (ErrorAbrupt.blocked reverse)
    (.object i,t)

def quiet : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem Bad.reject {h : Store} (ok : Realm h) (b : Bad) :
    let v := (b.argument h).1
    let t := (b.argument h).2
    Realm t ∧ v ≠ .undef ∧ ∀ (o : Object) (call : Calls Unit),
      rejectedText call (t.allocate o).2 v := by
  cases b with
  | symbol => exact ⟨ok,(by intro e;cases e),fun _ _ => symbol_rejected _ _ _⟩
  | blocked r =>
    have updated := ok.alloc (ErrorAbrupt.blocked r)
    refine ⟨updated,(by intro e;cases e),fun o call => ?_⟩
    exact missing_both call _ r (updated.alloc o).fuel (updated.alloc o).root
      (Heap.allocate_preserves (h.node_allocate (ErrorAbrupt.blocked r)) o)

theorem Realm.resolve {h : Store} (ok : Realm h) (f : Family) (call : Calls Unit) :
    Get call h f.ctor (varKey "prototype") (.object f.ctor) h.nodes.length
      (.normal (.object f.proto),h) := by
  have hit : f.constructorObject.own (varKey "prototype") =
      some (.data (.object f.proto) false false false) := by cases f <;> rfl
  exact Get.mono (fuel:=2) ⟨_,.own (ok.ctor f) hit,.data⟩ ok.fuel

def constructor (h : Store) (f : Family) (v : V) : Option (Outcome Unit V) := do
  let (.normal (.object p),t) ← Objects.get quiet h f.ctor (varKey "prototype")
    (.object f.ctor) h.nodes.length | none
  let (i,u) := t.allocate (ErrorRender.make p none)
  let result ← initMessage (ops quiet) u i v
  return result.map fun _ => .object i

def generic (v : V) : Object :=
  { prototype := some 0, properties := [(messageKey,.fresh v)] }

def render (h : Store) (v : V) :=
  let (i,u) := h.allocate (generic v)
  ErrorText.invoke (ops quiet) quiet u (.object i)

inductive Site where
  | constructor (family : Family)
  | render
  deriving Repr, Lean.ToExpr

def Site.receiver (v : V) : Site → Object
  | .constructor family => ErrorRender.make family.proto none
  | .render => generic v

def Site.run (h : Store) (v : V) : Site → Option (Outcome Unit V)
  | .constructor family => ErrorAbrupt.constructor h family v
  | .render => ErrorAbrupt.render h v

theorem failAt {h : Store} (ok : Realm h) (site : Site) (b : Bad) :
    let v := (b.argument h).1
    let t := (b.argument h).2
    let i := t.nodes.length
    let u := (t.allocate (site.receiver v)).2
    site.run t v = some (.typeError,u) ∧ Realm u ∧ t.node i = none ∧
      u.node i = some (site.receiver v) := by
  obtain ⟨realm,given,res⟩ := b.reject ok
  let v := (b.argument h).1
  let t := (b.argument h).2
  refine ⟨?_,realm.alloc (site.receiver v),t.allocate_fresh (site.receiver v),t.node_allocate (site.receiver v)⟩
  cases site with
  | constructor f =>
    have failure := rejected v (t.allocate (ErrorRender.make f.proto none)).1 given
      (Strings.coerce_iff.mpr (res (ErrorRender.make f.proto none) quiet))
    change constructor t f v = _
    rw [constructor,get_iff.mp (realm.resolve f quiet)]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [failure]
    rfl
  | render =>
    let u := (t.allocate (generic v)).2
    let i := t.nodes.length
    have fresh : u.node i = some (generic v) := t.node_allocate _
    have valid := realm.alloc (generic v)
    have name : Get quiet u i nameKey (.object i) 2 (.normal .undef,u) :=
      ⟨none,.parent fresh rfl rfl (.missing valid.root rfl rfl),.absent⟩
    have message : Get quiet u i messageKey (.object i) 2 (.normal v,u) :=
      ⟨some ⟨i,.fresh v⟩,.own fresh rfl,.data⟩
    exact ErrorText.invoke_iff.mpr (.normal (.defaultValue (name.mono valid.fuel))
      (.typeError (.converted (message.mono valid.fuel) given (res _ quiet))))

end JsProof.Test262.ErrorAbrupt
