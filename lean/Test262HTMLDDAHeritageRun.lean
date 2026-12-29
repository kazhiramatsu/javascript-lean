import Test262HTMLDDAHeritageBuild

/-! OrdinaryHasInstance only follows [[Prototype]] identities. In
particular, the HTMLDDA object's false ToBoolean result does not
truncate the chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAHeritage
open Objects
open HTMLDDAGetMethod (World Trace getter initial slot tag hostId)
open HTMLDDAIterator (call)
open GeneratorMeta (key)

def ops : HasInstance.Ops Trace := {
  callable := fun _ i => [fnProto,builtin,slot,base,subclass].contains i
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := read
  walk := HasInstance.ordinaryWalk}

def member (h : World) (i ctor : ObjectId) : Option Bool := do
  let (.normal (.object fn),t) ← Objects.get call h ctor symbol (.object ctor) h.nodes.length
    | none
  guard (fn = builtin)
  let (.normal b,_) ← HasInstance.run ops t (.object ctor) (.object i) | none
  return b

def Witness (ctor proto : ObjectId) :=
  Get call output ctor symbol (.object ctor) output.nodes.length (.normal (.object builtin),output) ∧
  Get call output ctor protoKey (.object ctor) output.nodes.length (.normal (.object proto),output) ∧
  HasInstance.ResultOf ops output (.object ctor) (.object value) (.normal true,output) ∧
  Reach output value proto ∧ member output value ctor = some true

theorem derived_member : Witness subclass subclassProto :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,HasInstance.run_iff.mp rfl,
    (HasInstance.ordinary_iff (h := output) (t := output) (v := value)
      (p := subclassProto) (b := true) rfl).2.mp rfl,rfl⟩

theorem base_member : Witness base slot :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,HasInstance.run_iff.mp rfl,
    (HasInstance.ordinary_iff (h := output) (t := output) (v := value)
      (p := slot) (b := true) rfl).2.mp rfl,rfl⟩

def memberships : Option (Bool × Bool) := do
  let (x,h) ← build
  return (← member h x subclass,← member h x base)

theorem both : memberships = some (true,true) := rfl

def check : Program → Bool
  | .superclass ty count => match reject with
    | some (.typeError,h) => ty && decide (h.extra.length = count)
    | _ => false
  | .prototype first second => decide (memberships = some (first,second))

def Verified (p : Program) : Prop :=
  Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1 (.normal tag,initial) ∧
  match p with
  | .superclass ty count => Rejected ∧ ty = true ∧ count = 0
  | .prototype first second =>
    Constructed ∧ Witness subclass subclassProto ∧ Witness base slot ∧
    first = true ∧ second = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨HTMLDDAGetMethod.published,?_⟩
  cases p with
  | superclass ty n =>
    change (ty && decide (0 = n)) = true at ok
    obtain ⟨yes,h⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨rejected,yes,(of_decide_eq_true h).symm⟩
  | prototype a b =>
    have pair := of_decide_eq_true ok
    rw [both] at pair
    obtain ⟨x,y⟩ := Prod.mk.inj (Option.some.inj pair)
    exact ⟨constructed,derived_member,base_member,x.symm,y.symm⟩

end JsProof.Test262.HTMLDDAHeritage
