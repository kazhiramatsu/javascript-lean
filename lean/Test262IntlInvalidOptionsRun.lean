import Test262IntlInvalidOptionsFrame
import Test262IntlInvalidOptionsRead
import ObjectIntlTrials
import Test262SymbolIdentity

/-!
For every actual input value, construct with that locale and option
object and derive the fresh abrupt completion. For-of Scripts must
also completely traverse the immutable array and evaluate every
message substitution before the harness starts the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInvalidOptions
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl
open Intl.Constraint (Column)
open IntlConstruction (ctor proto calls ops)
open IntlLocaleRange (codec)
open Scene

def bag (c : Column) (x : V) := c.option.literalBag x
def base (c : Column) (x : V) := initialFor c.service (bag c x)
def normalized (c : Column) (x : V) (empty : Bool) := stage c.service (bag c x) empty

def continueAt (c : Column) (box : Assign.Ops Unit) : Resolve.Continue Unit V :=
  fun _ _ v h => do
    let ⟨.normal i,t,_⟩ ← (Options.Site.mk c.service false).prepare box h v | none
    Options.select c.service calls i c.key (Constraint.finish strings c.rule 11) c.schedule t

def execute (c : Column) (x : V) (empty : Bool) (box : Assign.Ops Unit) :=
  Resolve.construct c.service (ops (base c x)) (fun _ => proto) ctor lists (locales empty)
    (.object 13) (base c x) (continueAt c box)

def renders (v : V) : Bool :=
  match codec.asText v with
  | some (.normal _) => true
  | _ => false

def valid (c : Column) (x : V) := renders x && Constraint.invalid codec c.rule x

structure Trial (c : Column) (x : V) (empty : Bool) : Prop where
  message : ∃ t, Strings.toText strings (base c x) x = some (.normal t,base c x)
  constructor : IntlConstruction.Selected c.service (base c x)
  conversion : Constraint.Denied strings calls c (normalized c x empty) 13 x
  run : ∀ box, execute c x empty box = some (LocaleEntry.range 11 (normalized c x empty))
  caught : let t := normalized c x empty
    t.node 11 = some {prototype:=some 0} ∧ t.node t.nodes.length = none ∧
    (LocaleEntry.range 11 t).2.node t.nodes.length = some {prototype:=some 11}

theorem render {x : V} (ok : renders x = true) (h : Store) :
    ∃ t, Strings.toText strings h x = some (.normal t,h) := by
  rw [renders] at ok
  split at ok
  next t eq =>
    refine ⟨t,Strings.coerce_iff.mpr ?_⟩
    cases x with
    | primitive d => exact .value (x:=.primitive d) rfl eq
    | object | symbol => cases eq
  next => contradiction

theorem trial {c x} (ok : valid c x = true) (empty : Bool) : Trial c x empty := by
  rw [valid,Bool.and_eq_true] at ok
  obtain ⟨root,parent,node⟩ := literal c.service (bag c x) empty
  have failed : Constraint.Denied strings calls c (normalized c x empty) 13 x :=
    Constraint.denied_at ok.2 _ root node
  let t := normalized c x empty
  refine ⟨render ok.1 _,selected _ _,failed,?_,parent,
    t.allocate_fresh {prototype:=some 11},t.node_allocate {prototype:=some 11}⟩
  intro box
  rw [execute,base,Scene.start]
  exact failed.range 11

def verify (p : Program) :=
  !p.values.isEmpty && decide (p.values.length ≤ Arrays.maxLength) && p.values.all (valid p.column)

structure Passed (p : Program) : Prop where
  nonempty : p.values.isEmpty = false
  loop : p.loop = true → Options.Trials.Input Symbols.Constant.iterator.id p.values
  typeOf : IntrinsicType.typeOf IntlConstruction.callable (.object ctor) = str "function"
  all : ∀ x ∈ p.values, Trial p.column x p.emptyLocales

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1,fun _ => Options.Trials.materialized _ _ (of_decide_eq_true ok.1.2),
    IntlConstruction.typeofCtor,fun _ mem => trial ((Values.checked_all _ _).mp ok.2 _ mem) _⟩
end JsProof.Test262.IntlInvalidOptions
