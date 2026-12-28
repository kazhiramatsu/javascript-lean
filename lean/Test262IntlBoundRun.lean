import Test262IntlBoundRealm
import Test262IntlBuiltin

/-! All observations use the same function in the state after assignment.
The table contains accessor names, not ordinary methods named format or compare.
The non-constructible function is either the intrinsic getter or its result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace JsProof.Test262.IntlBound
open Objects Objects.Intl.Bound
open GeneratorMeta (V key ascii str flag)

def check (p : Program) :=
  TemporalBuiltin.attached IntlAPI.constructors ["Intl"] p.service.name &&
    (IntlAPI.getters p.service.name).contains p.service.key

def Program.entry (p : Program) : Properties.Method :=
  let s := p.service
  match p.form with
  | .descriptor => ⟨["Intl",s.name,"prototype"],s.key,"get " ++ s.key,0⟩
  | .instance => ⟨["Intl",s.name,"prototype",s.key],"","",if s = .collator then 2 else 1⟩

def Program.builtin (p : Program) (i : ObjectId) : Option Properties.Method :=
  if i = p.form.fn then some p.entry else none

def Program.callable (p : Program) : IntrinsicType.Callability :=
  fun i => (p.builtin i).isSome || [1,4,6].contains i

theorem function (p : Program) : p.callable p.form.fn = true := by
  simp only [Program.callable,Program.builtin,ite_true]
  rfl

theorem node (p : Program) : p.result.node p.form.fn = some method := by
  rcases p with ⟨s,f⟩
  cases f <;> rfl

theorem tag_read (p : Program) (call : Calls Data) :
    Get call p.result p.form.fn Tagging.tagKey (.object p.form.fn) 3
      (.normal .undef,p.result) := by
  have base : p.result.node 0 = some {} := by rcases p with ⟨_,f⟩; cases f <;> rfl
  have parent : p.result.node 1 = some plain := by rcases p with ⟨_,f⟩; cases f <;> rfl
  exact ⟨none,Search.parent (node p) rfl rfl
    (Search.parent parent rfl rfl (Search.missing base rfl rfl)),Objects.Read.absent⟩

theorem display (p : Program) (realm : Boxing.Realm Data) (call : Calls Data) :
    Tagging.run (TemporalBuiltin.operations realm call p.callable)
      p.result (.object p.form.fn) = some (.normal (str "[object Function]"),p.result) := by
  let op := TemporalBuiltin.operations realm call p.callable
  have conversion : Lineage.coerce op.realm p.result (.object p.form.fn) =
      some (.normal p.form.fn,p.result) := rfl
  have ordinary : Arrays.Classifies op.brands p.result (.object p.form.fn)
      (.normal false) := .ordinary (node p) rfl rfl
  have hit : op.get p.result p.form.fn Tagging.tagKey (.object p.form.fn) =
      some (.normal .undef,p.result) := get_iff.mp (tag_read p call)
  have trace := Tagging.Describes.read conversion ordinary hit
  have slots : op.slots p.result p.form.fn = { callable := true } := by
    change Tagging.Slots.mk false (p.callable p.form.fn) false false false false false false = _
    rw [function]
  rw [slots] at trace
  apply Tagging.complete _ trace
  intro j t _ v o u handler _ _ proxy
  cases proxy

structure Verified (strict : Bool) (p : Program) : Prop where
  constructorPath : TemporalBuiltin.attached IntlAPI.constructors ["Intl"] p.service.name = true
  getterPath : p.service.key ∈ IntlAPI.getters p.service.name
  resolved : Resolved p.service strict
  evaluated : p.Evaluated
  stored : ∀ call, GlobalVar.Placed 2 call strict p.loaded (key (alias p.service))
    (.object p.form.fn) p.result
  tag : ∀ realm call, Tagging.run (TemporalBuiltin.operations realm call p.callable)
    p.result (.object p.form.fn) = some (.normal (str "[object Function]"),p.result)
  extensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary p.result
    (.object p.form.fn) = some (.normal (flag true),p.result)
  prototype : ∀ realm, Lineage.objectGet realm p.result (.object p.form.fn) =
    some (.normal (.object 1),p.result)
  own : IntrinsicOwn.Present p.result p.form.fn (key "prototype") false
  helper : ∃ entry, p.builtin p.form.fn = some entry ∧
    Constructors.HelperReturns (.method entry) false ∧
    ∀ b, Constructors.HelperReturns (.method entry) b → b = false

theorem verified {p : Program} (ok : check p = true) (strict : Bool) :
    Verified strict p := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_,resolved _ _,evaluated p,stored p strict,display p,
    IntrinsicIntegrity.Open.executed ⟨_,node p,rfl⟩ .extensible,?_,⟨_,node p,rfl⟩,
    ⟨p.entry,?_,Constructors.helper_false _,fun _ run => Constructors.helper_exact run⟩⟩
  · rcases p with ⟨s,_⟩
    cases s <;> exact .head _
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,node p,rfl⟩
  · exact ite_eq_left rfl

end JsProof.Test262.IntlBound
