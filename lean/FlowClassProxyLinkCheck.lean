import FlowClassProxyLinkNext

/-! A successful get or set consults the target's extensibility first.
    Only a non-extensible target needs a prototype comparison. False
    from set or prevent avoids every nested query. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

abbrev Route := ObjectId → Query → Work
def Models (route : Route) (machine : Machine) :=
  ∀ i q s, Same (route i q) s (machine s i q)

def result (v : V) : Work := .done (.normal v,[])
def failure (e : Error) : Work := .done (.abrupt e,[])

def compareProto (route : Route) (target : ObjectId)
    (m : Method) (proposal answer : V) : Work :=
  next (route target .extensible) fun status =>
    fetch (asFlag status) fun openTarget =>
    if openTarget then result answer
    else next (route target .get) fun actual =>
      if actual = proposal then result answer
      else failure (.inconsistent m)

def compareFlag (route : Route) (target : ObjectId) (m : Method)
    (required proposed : Bool) : Work :=
  next (route target .extensible) fun status =>
    fetch (asFlag status) fun b =>
    if b == required then result (flag proposed)
    else failure (.inconsistent m)

def validate (route : Route) (target : ObjectId) (q : Query) (v : V) : Work :=
  match q with
  | .get =>
    if (asProto v).isSome then compareProto route target .get v v
    else failure .invalidPrototype
  | .set p =>
    if Properties.truthy v then compareProto route target .set (fromProto p) (flag true)
    else result (flag false)
  | .extensible =>
    let claim := Properties.truthy v
    compareFlag route target .extensible claim claim
  | .prevent =>
    if Properties.truthy v then compareFlag route target .prevent false true
    else result (flag false)

variable {route : Route} {vm : Machine}

theorem compare_proto (ok : Models route vm) (target m proposal answer s) :
    Same (compareProto route target m proposal answer) s
      (prototypeCheck vm s target m proposal answer) := by
  rw [compareProto,prototypeCheck]
  apply (ok target .extensible s).then_do
  intro status t
  apply Same.fetch
  intro b
  cases b with
  | true => rfl
  | false =>
    apply (ok target .get t).then_do
    intro actual u
    by_cases eq : actual = proposal
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    rw [ite_eq_right eq,ite_eq_right eq]; rfl

theorem compare_flag (ok : Models route vm) (target m required proposed s) :
    Same (compareFlag route target m required proposed) s
      (extensibleCheck vm s target m required proposed) := by
  rw [compareFlag,extensibleCheck]
  apply (ok target .extensible s).then_do
  intro status t
  apply Same.fetch
  intro b
  cases b == required <;> rfl

theorem validated (ok : Models route vm) (target q v s) :
    Same (validate route target q v) s (ProxyPrototype.validate vm target q v s) := by
  cases q with
  | get =>
    rw [validate,ProxyPrototype.validate]
    cases (asProto v).isSome with
    | true => exact compare_proto ok ..
    | false => rfl
  | set p =>
    rw [validate,ProxyPrototype.validate]
    cases Properties.truthy v with
    | true => exact compare_proto ok ..
    | false => rfl
  | extensible => exact compare_flag ok ..
  | prevent =>
    rw [validate,ProxyPrototype.validate]
    cases Properties.truthy v with
    | true => exact compare_flag ok ..
    | false => rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
