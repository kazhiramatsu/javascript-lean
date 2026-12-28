import Test262DescriptorFactoryWorld

/-! Install an ordinary accessor whose getter returns a new closure.
The opaque body is callable only through the table below. All ordinary
installations use ToPropertyDescriptor followed by the standard
DefineOwnProperty operation on the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFactory
open Objects
open DescriptorScripts (Store State Body V guard_then)
open Values (Text)

def object (h : Store) (x : String) : Option ObjectId := do
  let .object i ← DescriptorScripts.lookup h x | none
  guard (DescriptorScripts.ordinary h i)
  return i

def single (fs : Functions) (h : Store) (i : ObjectId) (key : Key) (src : ObjectId) :
    Option Store := do
  let (.normal (.object j),t) ← Objects.Properties.defineProperty .object (hooks fs)
    h h.nodes.length (.object i) key (.object src) | none
  guard (j == i && !t.extra.invalid)
  return t

def Single (fs : Functions) (h : Store) (i : ObjectId) (key : Key) (src : ObjectId)
    (t : Store) : Prop :=
  t.extra.invalid = false ∧ ∃ d s,
    Objects.Properties.Converts (hooks fs) src h.nodes.length h {} Objects.Properties.order (.normal d,s) ∧
    Objects.Properties.Applies .object s i key d (.normal (.object i),t)

theorem single_iff {fs h i key src t} :
    single fs h i key src = some t ↔ Single fs h i key src t := by
  unfold single
  constructor
  · intro ok
    obtain ⟨⟨r,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | primitive | symbol => cases ok
      | object j =>
        obtain ⟨both,eq⟩ := guard_then.mp ok
        cases eq
        obtain ⟨same,good⟩ := Bool.and_eq_true_iff.mp both
        cases Nat.eq_of_beq_eq_true same
        obtain ⟨d,s,_,_,converted,_⟩ := Objects.Properties.successful_definition ran
        rw [Objects.Properties.after_conversion converted] at ran
        exact ⟨(Bool.not_eq_true' _).mp good,d,s,Objects.Properties.convert_iff.mp converted,
          Objects.Properties.applyOne_iff.mp ran⟩
  · rintro ⟨good,d,s,converted,applied⟩
    have read : Objects.Properties.toDescriptor (hooks fs) h h.nodes.length (.object src) =
        some (.normal d,s) := Objects.Properties.convert_iff.mpr converted
    rw [Objects.Properties.after_conversion read,Objects.Properties.applyOne_iff.mpr applied]
    exact guard_then.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _,(Bool.not_eq_true' _).mpr good⟩,rfl⟩

def attach (w : World) (i j : ObjectId) (key : Text) (body : Body) (out : Outcome State V) :
    Option World := do
  let (.normal (.object f),u) := out | none
  let descriptor ← u.node j
  let t := u.setNode j (descriptor.put Objects.Properties.Field.getter.key (.fresh (.object f)))
  let fs := (f,body)::w.factories
  let s ← single fs t i (.string key) j
  return ⟨s,fs⟩

def install (w : World) (x : String) (key : Text) (body : Body) : Option World := do
  let i ← object w.heap x
  let (j,h) := w.heap.allocate DescriptorScripts.normalObject
  attach w i j key body (DescriptorScripts.closure h .opaqueFunction)

theorem installed {w x key body z} (ok : install w x key body = some z) :
    ∃ i f src t, object w.heap x = some i ∧ z.factories = (f,body)::w.factories ∧
      z.factories.lookup f = some body ∧ Single z.factories t i (.string key) src z.heap := by
  unfold install at ok
  obtain ⟨i,hit,ok⟩ := Assign.bind_some_iff.mp ok
  change attach w i w.heap.nodes.length key body
    (DescriptorScripts.closure (w.heap.allocate DescriptorScripts.normalObject).2 .opaqueFunction) = _ at ok
  generalize born : DescriptorScripts.closure _ _ = out at ok
  unfold attach at ok
  obtain ⟨r,u⟩ := out
  cases r with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | symbol | primitive => cases ok
    | object f =>
      obtain ⟨o,_,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨s,step,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      refine ⟨i,f,_,_,hit,rfl,?_,single_iff.mp step⟩
      have same : (f == f) = true := Nat.beq_refl _
      change List.lookup f ((f,body)::w.factories) = some body
      rw [List.lookup,same]

end JsProof.Test262.DescriptorFactory
