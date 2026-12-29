import Test262ErrorAbruptArgument

/-!
A getter receives the original object and no arguments. The newly thrown harness error survives as an object with its own message and the inherited Test262Error constructor. The first lookup can abort regardless of the message descriptor.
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

def testCtor := 17
def testProto := 18
def testPrototype : Object :=
  { prototype := some 0,properties := [(varKey "constructor",.data (.object testCtor) true false true)] }

def initial := ((ErrorFamily.initial.allocate {}).2.allocate testPrototype).2

structure Prepared (h : Store) : Prop extends Realm h where
  harness : h.node testProto = some testPrototype

theorem boot : Prepared initial :=
  ⟨(start.alloc {}).alloc testPrototype,rfl⟩

theorem Prepared.more {h : Store} (ok : Prepared h) (o : Object) :
    Prepared (h.allocate o).2 :=
  ⟨ok.toRealm.alloc o,Heap.allocate_preserves ok.harness o⟩

def testError (s : Text) : Object :=
  { prototype := some testProto, properties := [(messageKey,.fresh (text s))] }

def getter (g self : ObjectId) (s : Text) : Calls Unit := fun fn this args h =>
  if fn = g ∧ this = .object self ∧ args = [] then
    let (i,u) := h.allocate (testError s)
    (.throwValue (.object i),u)
  else (.typeError,h)

theorem entered (g self : ObjectId) (s : Text) (h : Store) :
    getter g self s g (.object self) [] h =
      (.throwValue (.object h.nodes.length),(h.allocate (testError s)).2) := by
  rw [getter,ite_eq_left ⟨rfl,rfl,rfl⟩]
  rfl

theorem brand {h : Store} (ok : Prepared h) (s : Text) (call : Calls Unit) :
    let u := (h.allocate (testError s)).2
    let i := h.nodes.length
    h.node i = none ∧ u.node i = some (testError s) ∧
    Get call u i (varKey "constructor") (.object i) u.nodes.length (.normal (.object testCtor),u) := by
  have valid := ok.more (testError s)
  exact ⟨h.allocate_fresh (testError s),h.node_allocate (testError s),Get.mono (fuel:=2)
    ⟨some ⟨testProto,.data (.object testCtor) true false true⟩,
     .parent (h.node_allocate (testError s)) rfl rfl (.own valid.harness rfl),.data⟩ valid.fuel⟩

theorem abruptLookup {h : Store} (fuel : 2 ≤ h.nodes.length) {o : Object}
    (receiver : h.node i = some o) (slot : o.own k = some (.accessor (some g) none e c))
    (s : Text) (call : Calls Unit) (access : call g (.object i) [] h =
      (.throwValue (.object h.nodes.length),(h.allocate (testError s)).2))
    (fallback : Text) :
    ErrorText.ReadField (ops call) call h i k fallback
      (.throwValue (.object h.nodes.length),(h.allocate (testError s)).2) := by
  refine .thrown ?_
  rw [← access]
  exact Get.mono (fuel:=2)
    ⟨some ⟨i,.accessor (some g) none e c⟩,.own receiver slot,.getter⟩ fuel

theorem stops_at_name {h : Store} (fuel : 2 ≤ h.nodes.length) {o : Object}
    (receiver : h.node i = some o) (slot : o.own nameKey = some (.accessor (some g) none e c))
    (s : Text) (call : Calls Unit) (access : call g (.object i) [] h =
      (.throwValue (.object h.nodes.length),(h.allocate (testError s)).2)) :
    ErrorText.invoke (ops call) call h (.object i) =
      some (.throwValue (.object h.nodes.length),(h.allocate (testError s)).2) :=
  ErrorText.before_message (abruptLookup fuel receiver slot s call access _)

inductive Field where
  | name | message
  deriving Repr, Lean.ToExpr

def Field.key : Field → Key
  | .name => nameKey
  | .message => messageKey

def Field.ownObject (f : Field) (g : ObjectId) : Object :=
  { prototype := some 0,properties := [(f.key,.accessor (some g) none true true)] }

def Field.receiver (f : Field) (h : Store) :=
  let (g,u) := h.allocate {}
  (u.allocate (f.ownObject g))

def Field.show (f : Field) (h : Store) :=
  let (i,t) := f.receiver h
  let call := getter h.nodes.length i []
  ErrorText.invoke (ops call) call t (.object i)

theorem Field.throws {h : Store} (ok : Prepared h) (f : Field) :
    let t := (f.receiver h).2
    let i := t.nodes.length
    let u := (t.allocate (testError [])).2
    f.show h = some (.throwValue (.object i),u) ∧ Prepared u ∧
      t.node i = none ∧ u.node i = some (testError []) ∧
      Get quiet u i (varKey "constructor") (.object i) u.nodes.length (.normal (.object testCtor),u) := by
  let g := h.nodes.length
  let j := (f.receiver h).1
  let t := (f.receiver h).2
  have valid : Prepared t := (ok.more {}).more (f.ownObject g)
  have own : t.node j = some (f.ownObject g) := (h.allocate {}).2.node_allocate _
  refine ⟨?_,valid.more _,brand valid [] quiet⟩
  cases f with
  | name =>
    exact stops_at_name valid.fuel own (g:=g) (e:=true) (c:=true) rfl []
      (getter g j []) (entered g j [] t)
  | message =>
    have missing : Get (getter g j []) t j nameKey (.object j) 2 (.normal .undef,t) :=
      ⟨none,.parent own rfl rfl (.missing valid.root rfl rfl),.absent⟩
    exact ErrorText.invoke_iff.mpr (.normal (.defaultValue (missing.mono valid.fuel))
      (.thrown (abruptLookup valid.fuel own (g:=g) (e:=true) (c:=true) rfl []
        (getter g j []) (entered g j [] t) [])))

end JsProof.Test262.ErrorAbrupt
