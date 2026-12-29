import Test262IteratorLazy
import Test262ArraySyntax

/-! A pristine empty array iterator, a current-realm RangeError
constructor, and an optional object whose @@toPrimitive method
returns a fresh ordinary object. The hook requires the original
receiver and the explicit "number" hint. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLimits
open Objects
open IteratorTrace (Cell Memory root stuck allocate)
open IteratorPlan (hidden staticRead static_get)
open IteratorProxyValue (errorId errorPrototype)
open GeneratorMeta (V key)
open Iteration.Guard (Context)

def rangeId := IteratorInputs.start.nodes.length
def home : Memory :=
  let ctor := IteratorPlan.ctorObject (rangeId+1) (some errorId)
  let proto : Object := {prototype := some errorPrototype, properties := [(key "constructor",hidden rangeId)]}
  ((IteratorInputs.start.allocate ctor).2.allocate proto).2

def raise (h : Memory) : V × Memory :=
  let (id,t) := h.allocate {prototype := some (rangeId+1)}
  (.object id,t)

theorem raised (h : Memory) :
    ∃ id t, raise h = (.object id,t) ∧ h.node id = none ∧
      t.node id = some {prototype := some (rangeId+1)} :=
  ⟨_,_,rfl,h.allocate_fresh {prototype := some (rangeId+1)},h.node_allocate _⟩

theorem range_constructor (calls : Calls Cell) :
    Get calls home (rangeId+1) (key "constructor") (.object (rangeId+1)) home.nodes.length
      (.normal (.object rangeId),home) := static_get rfl _

structure Site where
  fn : ObjectId
  owner : ObjectId

def install (h : Memory) : Site × Memory :=
  let (fn,t) := h.allocate IteratorShape.ordinaryFunction
  let (i,u) := t.allocate {prototype := some root, properties :=
    [(.symbol Symbols.Constant.toPrimitive.id,.fresh (.object fn))]}
  (⟨fn,i⟩,u)

def prepare (h : Memory) (declared : Bool) : Option Site × Memory :=
  if declared then
    let (site,t) := install h
    (some site,t)
  else (none,h)

def hooks (site : Option Site) : Assignment.Closing.Hooks Cell where
  callable h fn := site.any (fun x => fn == x.fn) || IteratorInputs.hooks.callable h fn
  call fn self args h :=
    if let some x := site then
      if fn == x.fn then
        if decide (self = .object x.owner) &&
            decide (args = [Conversion.Exotic.argument (some .number)]) then
          allocate h {prototype := some root}
        else stuck h
      else IteratorInputs.hooks.call fn self args h
    else IteratorInputs.hooks.call fn self args h

def context (site : Option Site) : Context Cell :=
  {IteratorInputs.context with hooks := hooks site, rangeError := raise}

theorem returned_object (x : Site) (h : Memory) :
    (hooks (some x)).call x.fn (.object x.owner)
      [Conversion.Exotic.argument (some .number)] h = allocate h {prototype := some root} := by
  dsimp only [hooks]
  rw [show (x.fn == x.fn) = true from Nat.beq_refl _,
    decide_eq_true (show Objects.Value.object x.owner = .object x.owner from rfl)]
  rfl

theorem rejected_object {x : Site} {h : Memory}
    (read : (context (some x)).conversion.get h x.owner (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal (.object x.fn),h)) :
    Strings.toNumber (context (some x)).numeric h (.object x.owner) =
      some (.typeError,(h.allocate {prototype := some root}).2) := by
  apply Strings.coerce_iff.mpr
  apply Strings.Coerced.typeError
  have callable : (context (some x)).conversion.callable h (.object x.fn) = true := by
    change (x.fn == x.fn || IteratorInputs.hooks.callable h x.fn) = true
    rw [show (x.fn == x.fn) = true from Nat.beq_refl _]
    rfl
  have called : (context (some x)).conversion.call h (.object x.fn) (.object x.owner)
      [Conversion.Exotic.argument (some .number)] = some (allocate h {prototype := some root}) :=
    congrArg some (returned_object x h)
  exact Conversion.Exotic.FromObject.called read rfl callable called

theorem bigint_rejected (site : Option Site) (h : Memory) (z : Int) :
    Strings.toNumber (context site).numeric h (.primitive (.big z)) = some (.typeError,h) := rfl

theorem symbol_rejected (site : Option Site) (h : Memory) (id : SymbolId) :
    Strings.toNumber (context site).numeric h (.symbol id) = some (.typeError,h) := rfl

end JsProof.Test262.IteratorLimits
