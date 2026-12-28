import Test262RegExpSplitSite
import Test262ConstructorCalls
import Test262Methods

/-! Borrow Date.now from the standard method table. The assignment
reads Date and its method, without evaluating the clock. The method's
lack of [[Construct]] is fixed by §18. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitSpecies
open Objects
open StringScripts (World proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpProtocol (Operand Evaluated evaluated)

def date := RegExpSplitRealm.initial.nodes.length
def now := date + 1
def nowMethod : JsProof.Test262.Properties.Method := ⟨["Date"],"now","now",0⟩
def methods := JsProof.Test262.Properties.standard "Date"

def initial : World :=
  let h := RegExpSplitRealm.initial
  let g := ((h.node globalId).getD {}).put (key "Date") (BoxedBrand.link date)
  let d := proto functionPrototype [(key "now",BoxedBrand.link now)]
  (((h.setNode globalId g).allocate d).2.allocate (proto functionPrototype)).2

def nowPath : List Lookup :=
  [⟨globalId,key "Date",.object date⟩,⟨date,key "now",.object now⟩]

theorem date_method :
    Resolved initial nowPath ∧ Constructors.Binds methods ["Date","now"] nowMethod ∧
    ¬ Constructors.Constructible (.method nowMethod) :=
  ⟨resolved rfl,Constructors.lookup_iff.mp rfl,Constructors.method_not_constructor nowMethod⟩

inductive Input where
  | operand (val : Operand)
  | object
  | clock
  | poison
  deriving Lean.ToExpr

abbrev Mark := Option ObjectId

def input (arg : Input) (h : World) : Option (Objects.Value × Mark × World) :=
  match arg with
  | .operand v => do return (← Operand.eval h none v,none,h)
  | .object =>
    let (i,t) := h.allocate (proto 0)
    some (.object i,none,t)
  | .clock =>
    if resolve h nowPath then some (.object now,none,h) else none
  | .poison =>
    let (fn,t) := RegExpMatch.closure h
    some (.object fn,some fn,t)

inductive InputRead (h : World) : Input → Objects.Value → Mark → World → Prop where
  | operand : Evaluated h none x v → InputRead h (.operand x) v none h
  | object : h.allocate (proto 0) = (i,t) → h.node i = none →
      InputRead h .object (.object i) none t
  | clock : Resolved h nowPath → ¬ Constructors.Constructible (.method nowMethod) →
      InputRead h .clock (.object now) none h
  | poison : RegExpMatch.closure h = (fn,t) → InputRead h .poison (.object fn) (some fn) t

theorem read_input (ok : input arg h = some (v,m,t)) : InputRead h arg v m t := by
  cases arg with
  | operand x =>
    obtain ⟨d,ev,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .operand (evaluated ev)
  | object => cases ok;exact .object rfl (h.allocate_fresh (proto 0))
  | clock =>
    rw [input] at ok
    split at ok
    next ready => cases ok;exact .clock (resolved ready) date_method.2.2
    next => cases ok
  | poison => cases ok;exact .poison rfl

end JsProof.Test262.RegExpSplitSpecies
