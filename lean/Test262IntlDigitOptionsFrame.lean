import Test262IntlInvalidOptionsFrame
import ObjectIntlDigitsLiteral

/-!
Construct with the exact locale input and fresh literal. The
continuation reads the actual options heap. The extracted digit state
selects a normal instance, a fresh RangeError or the TypeError branch.
The ordered read proof covers the executed prefix, including the early
roundingIncrement checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl
open Intl.Digits (Input Limits Reason Parts check Evaluated)
open Intl.Digits.Access (Entries literal)
open IntlConstruction (ctor proto calls ops)
open IntlInvalidOptions.Scene (initialFor made stage lists en)

inductive LocalesArg where
  | missing | english | empty
  deriving Repr, Lean.ToExpr, DecidableEq

def LocalesArg.value : LocalesArg → V
  | .missing => .undef
  | .english => en
  | .empty => .object 12

def base (xs : Entries) := initialFor .number (literal xs)
def before (arg : LocalesArg) (xs : Entries) :=
  match arg with
  | .english => stage .number (literal xs) false
  | _ => made .number (literal xs)

def exit (out : Except Reason Parts) (i : ObjectId) (h : Store) : Outcome Unit V :=
  match out with
  | .ok _ => (.normal (.object i),h)
  | .error .kind => (.typeError,h)
  | .error _ => LocaleEntry.range 11 h

def after (defaults : Limits) : Resolve.Continue Unit V :=
  fun i _ v h => do
    let .object ref := v | none
    let bag ← h.node ref
    let fields ← Digits.Access.read bag
    return exit (check fields defaults) i h

def execute (arg : LocalesArg) (xs : Entries) (defaults : Limits) :=
  Resolve.construct .number (ops (base xs)) (fun _ => proto) ctor lists arg.value
    (.object 13) (base xs) (after defaults)

structure Constructed (arg : LocalesArg) (xs : Entries) (defaults : Limits)
    (a : Input) (r : Except Reason Parts) : Prop where
  ctor : IntlConstruction.Selected .number (base xs)
  created : (before arg xs).node 14 = some (ConstructorRealm.instanceObject proto)
  prototype : (before arg xs).node 11 = some {prototype:=some 0}
  fresh : (before arg xs).node (before arg xs).nodes.length = none
  error : (LocaleEntry.range 11 (before arg xs)).2.node (before arg xs).nodes.length =
    some {prototype:=some 11}
  options : ∀ box, (Options.Site.mk .number false).prepare box (before arg xs) (.object 13) =
    some ⟨.normal 13,before arg xs,[]⟩
  computed : Digits.Access.Read (literal xs) a
  ordered : Digits.Access.Walk calls (before arg xs) 13 (literal xs) (Digits.Access.schedule r)
  decision : Evaluated a defaults r
  run : execute arg xs defaults = some (exit r 14 (before arg xs))

theorem constructed (arg : LocalesArg) {xs : Entries} {defaults : Limits}
    {a : Input} {r : Except Reason Parts}
    (read : Digits.Access.read (literal xs) = some a) (ok : check a defaults = r) :
    Constructed arg xs defaults a r := by
  have root : (before arg xs).node 0 = some {} := by cases arg <;> rfl
  have bag : (before arg xs).node 13 = some (literal xs) := by cases arg <;> rfl
  let h := before arg xs
  refine ⟨IntlInvalidOptions.Scene.selected _ _,?_,?_,h.allocate_fresh {prototype:=some 11},
    Heap.node_allocate h {prototype:=some 11},fun _ => rfl,
    Digits.Access.interpreted read,Digits.Access.walk calls root bag (Digits.Access.plain xs) _,
    Digits.evaluated ok,?_⟩
  · cases arg <;> rfl
  · cases arg <;> rfl
  have run (tags : Canonical.Tags) : after defaults 14 tags (.object 13) (before arg xs) =
      some (exit r 14 (before arg xs)) := by
    rw [after]
    rw [bag]
    change (Digits.Access.read (literal xs)).bind _ = _
    rw [read,← ok]
    rfl
  cases arg with
  | missing =>
    rw [execute,base,Resolve.allocated (IntlInvalidOptions.Scene.allocate _ _)]
    exact run []
  | empty =>
    rw [execute,base,LocalesArg.value,show Objects.Value.object 12 =
      IntlInvalidOptions.Scene.locales true from rfl,IntlInvalidOptions.Scene.start]
    exact run _
  | english =>
    rw [execute,base,LocalesArg.value,show en =
      IntlInvalidOptions.Scene.locales false from rfl,IntlInvalidOptions.Scene.start]
    exact run _

end JsProof.Test262.IntlDigitOptions
