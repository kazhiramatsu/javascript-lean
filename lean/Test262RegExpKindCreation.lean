import Test262RegExpKindRealm

/-! Evaluate the operand before testing call or construction ability.
The fresh RegExp lacks both internal methods, even when the inherited
constructor property holds an actual constructor. An attempt yields a
TypeError before any supplied implementation can be invoked. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind
open Objects
open StringScripts (World State)
open IntrinsicVerify (Capabilities)
open RegExpModifier (Source createRx entered Entered)
open PrimitiveDispatch (Mode Invoke dispatch fresh capable wrapper rejected)
open RegExpInvalid (harnessName)

inductive Target where
  | intrinsic (x : Family)
  | receiver (s : Source)
  | attempt (s : Source) (m : Mode)
  deriving Lean.ToExpr, Repr

structure Frame where
  heap : World
  caps : Capabilities
  id : ObjectId

def receiver (h : World) (i : ObjectId) : Frame := ⟨h,fresh intrinsic i,i⟩

def caught (r : Frame) : Frame :=
  let (i,t) := r.heap.allocate (RegExpFault.fault typePrototype)
  ⟨t,fresh r.caps i,i⟩

def produce : Target → Option Frame
  | .intrinsic x => some ⟨initial.heap,intrinsic,x.id⟩
  | .receiver s => do
    let (_,i,t) ← createRx initial s
    return receiver t.heap i
  | .attempt s mode => do
    let (_,i,t) ← createRx initial s
    let r := receiver t.heap i
    if capable r.caps mode (.object i) then none
    else return caught r

def Prevents (r : Frame) (m : Mode) :=
  capable r.caps m (.object r.id) = false ∧
    ∀ invoke : Invoke State, ∀ args,
      dispatch r.caps invoke m (.object r.id) (.normal args,r.heap) = (.typeError,r.heap)

def NonFunction (r : Frame) :=
  (∀ m, Prevents r m) ∧
    IntrinsicType.typeOf r.caps.callable (.object r.id) = GeneratorMeta.str "object"

theorem plain (h : World) (i : ObjectId) : NonFunction (receiver h i) := by
  constructor
  · intro mode
    have denied := wrapper intrinsic i mode
    exact ⟨denied,fun invoke args => rejected _ invoke _ _ args h denied⟩
  · change (if (fresh intrinsic i).callable i then GeneratorMeta.str "function" else _) = _
    have denied : (fresh intrinsic i).callable i = false := wrapper intrinsic i .call
    rw [denied]
    rfl

def FreshError (r : Frame) :=
  let out := caught r
  r.heap.node out.id = none ∧ out.heap.node out.id = some (RegExpFault.fault typePrototype) ∧
    (∀ j o, r.heap.node j = some o → out.heap.node j = some o) ∧
    (∀ j, j ≠ out.id → ∀ m, capable out.caps m (.object j) = capable r.caps m (.object j))

theorem fresh_error (r : Frame) : FreshError r :=
  ⟨r.heap.allocate_fresh (RegExpFault.fault typePrototype),
    r.heap.node_allocate (RegExpFault.fault typePrototype),
    fun _ _ old => Heap.allocate_preserves old (RegExpFault.fault typePrototype),
    fun _ ne m => PrimitiveDispatch.unchanged _ ne m⟩

inductive Produced : Target → Frame → Prop where
  | intrinsicRef : x.global.Read initial.heap →
      Produced (.intrinsic x) ⟨initial.heap,intrinsic,x.id⟩
  | created : Entered initial s p i t → NonFunction (receiver t.heap i) →
      Produced (.receiver s) (receiver t.heap i)
  | failed : harnessName.Read initial.heap → Entered initial s p i t →
      Prevents (receiver t.heap i) m → FreshError (receiver t.heap i) →
      Produced (.attempt s m) (caught (receiver t.heap i))

theorem produced (ok : produce target = some r) : Produced target r := by
  cases target with
  | intrinsic x => cases ok;exact .intrinsicRef (installed x).1
  | receiver s =>
    obtain ⟨⟨p,i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .created (entered made) (plain _ _)
  | attempt s m =>
    obtain ⟨⟨p,i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    change (if capable (receiver t.heap i).caps m (.object i) then none
      else some (caught (receiver t.heap i))) = some r at done
    rw [show capable (receiver t.heap i).caps m (.object i) = false from ((plain _ _).1 m).1] at done
    cases done
    exact .failed (harnessName.read rfl) (entered made) ((plain _ _).1 m) (fresh_error _)

end JsProof.Test262.RegExpKind
