import Test262FunctionNewAccessor
import Test262FunctionNewPrototype

/-!
Normalized observations and their ordinary-heap evidence. The same operations succeed in sloppy and strict code. The empty for-in walk never evaluates an unbound target, and the attempted call of a fresh receiver is handled as a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

open Values (Text)
open Accessor (Where)

inductive Mode | plain | properties
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.localName : Form → String
  | .declaration => "__func"
  | .expression => "__gunc"

structure Request where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def requested (p : Where) : Request := ⟨true,false,p.deletable⟩

inductive Program where
  | inheritField (form : Form) (value other : Text)
  | noncallable (value other : Text)
  | fallback (form : Form) (value : Nat) (expected : Text)
  | method (form : Form) (value : Text)
  | created (form : Form)
  | arity (first second : Nat)
  | metadata (form : Form) (expected : Text)
  | lineage
  | constructor (expected : Text) (d : Request) (sentinel : Text)
  | prototype (unexpected : Nat) (tag : Text) (d : Request) (sentinel : Text)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .constructor .. | .prototype .. => .properties
  | _ => .plain

abbrev string (s : Text) : V := .primitive (.text s)

/-- Each tuple represents the data read by a single verifyProperty call.
The direct tests and thrown-error guards use their scalar observations. -/
inductive Reading where
  | scalar (v : V)
  | attributes (w e c : Bool)
  | typeError
  deriving DecidableEq, Lean.ToExpr

def Request.asReading (r : Request) : Reading := .attributes r.writable r.enumerable r.configurable

def Program.actual : Program → List Reading
  | .inheritField _ x _ => [.scalar (flag true),.scalar (string x)]
  | .noncallable .. => [.typeError]
  | .fallback .. => [.scalar (str "number"),.scalar (flag true)]
  | .method _ x => [.scalar (flag true),.scalar (string x)]
  | .created .. => [.scalar (flag true)]
  | .arity .. => [.scalar (num 0),.scalar (num 3)]
  | .metadata .. => [.scalar (str "object"),.scalar (flag true),.scalar (flag false)]
  | .lineage => [.scalar (flag true),.scalar (flag true)]
  | .constructor .. => [.scalar (str "function"),(requested .constructor).asReading,.scalar (str "data")]
  | .prototype .. => [.scalar (flag true),.scalar (str "[object Object]"),
      (requested .prototype).asReading,.scalar (str "data")]

def Program.required : Program → List Reading
  | .fallback _ _ x => [.scalar (string x),.scalar (flag true)]
  | .arity m n => [.scalar (num m),.scalar (num n)]
  | .metadata _ x => [.scalar (string x),.scalar (flag true),.scalar (flag false)]
  | .constructor x d sentinel => [.scalar (string x),d.asReading,.scalar (string sentinel)]
  | .prototype _ tag d sentinel => [.scalar (flag true),.scalar (string tag),d.asReading,
      .scalar (string sentinel)]
  | .inheritField _ x _ | .method _ x => [.scalar (flag true),.scalar (string x)]
  | .noncallable .. => [.typeError]
  | .created .. => [.scalar (flag true)]
  | .lineage => [.scalar (flag true),.scalar (flag true)]

def check (p : Program) : Bool := decide (p.actual = p.required)

open Accessor (ready afterProbe final own withBoth expect)

def Probed (where_ : Where) (call : Calls Accessor.State) :=
  let p := where_
  let h := ready p
  Accessor.own withBoth 0 (key "constructor") = some (.data (.object 2) true false true) ∧
  DescriptorScripts.applyFields .object withBoth p.intrinsic p.whereKey Accessor.fields =
    some (.normal (.object p.intrinsic), Accessor.install p) ∧
  own h p.intrinsic p.whereKey = some Accessor.interceptor ∧
  own h p.target p.whereKey = some p.old ∧ h.extra = withBoth.extra ∧
  Get call h 9 (key "prototype") (.object 9) 1 (.normal (.object 8),h) ∧
  Get call h p.target p.whereKey (.object p.target) 1 (.normal (.object p.field),h) ∧
  Get call h 8 (.symbol 1) (.object 8) 2 (.normal .undef,h) ∧
  DescriptorScripts.verifyPresent h p.target p.whereKey p.old (expect true false p.deletable) false =
    some (afterProbe p) ∧
  own (afterProbe p) p.target p.whereKey = (if p.deletable then none else some p.old) ∧
  (afterProbe p).extra = withBoth.extra ∧
  DescriptorScripts.lookup (final p) "data" = some (str "data") ∧ (final p).extra.invalid = false

theorem probed (p call) : Probed p call := by
  obtain ⟨a,_,b,c,d⟩ := Accessor.installs p
  obtain ⟨e,f,g,_⟩ := Accessor.shadow p call .undef
  obtain ⟨_,_,i,j,k⟩ := Accessor.probe p
  exact ⟨Accessor.before.1,a,b,c,d,e,f,g,i,j,k,Accessor.data p⟩

def Inherited (call : Calls Unit) (form : Form) (x : V) :=
  Set call (proto form) 5 (key "type") x (.object 5) 3 (.normal true,typed form x) ∧
  Set call (factory form x) 7 (key "prototype") (.object 5) (.object 7) 1 (.normal true,linked form x) ∧
  Base.Constructed call noop 0 7 1 (linked form x) (.normal (.object 8),born form x) ∧
  (born form x).node 8 = some {prototype := some 5} ∧
  Objects.Lineage.contains (born form x) 8 5 = some true ∧
  Get call (born form x) 8 (key "type") (.object 8) 2 (.normal x,born form x)

def Created (name : String) (call : Calls Unit) :=
  let h := prepared name
  Get call h 5 (key "length") (.object 5) 1 (.normal (num 0),h) ∧
  Get call h 5 (key "prototype") (.object 5) 1 (.normal (.object 4),h) ∧
  Get call h 4 (key "constructor") (.object 4) 1 (.normal (.object 5),h) ∧
  Objects.Lineage.contains h 5 1 = some true ∧
  Objects.ForIn.Walk Objects.ForIn.still h (Objects.ForIn.start 4) [] h

/-- Exact heap observations for each source form. No property access
depends on a particular implementation of getter or setter callbacks.
A blank constructor allocates a fresh ordinary object; only the
function-valued prototype variant attempts to call that receiver. -/
def Program.steps (call : Calls Unit) (hooks : Calls Accessor.State) : Program → Prop
  | .inheritField f x _ => Inherited call f (string x)
  | .noncallable x _ =>
    Inherited call .declaration (string x) ∧
    let h := born .declaration (string x)
    let functions := [1,2,3,5,7]
    requireCall functions 5 h = (.normal 5,h) ∧ requireCall functions 8 h = (.typeError,h)
  | .fallback _ n _ =>
    let v := num n
    let h := replaced v
    Set call (prepared "__FACTORY") 5 (key "prototype") v (.object 5) 1 (.normal true,h) ∧
    Get call h 5 (key "prototype") (.object 5) 1 (.normal v,h) ∧
    Base.Constructed call noop 0 5 1 h (.normal (.object 6),fromRoot v) ∧
    Objects.Lineage.contains (fromRoot v) 6 0 = some true
  | .method _ s =>
    let x := string s
    Set call (shapeLiteral x) 5 (key "prototype") (.object 6) (.object 5) 1 (.normal true,shapeFactory x) ∧
    Base.Constructed call noop 0 5 1 (shapeFactory x) (.normal (.object 9),device x) ∧
    Get call (device x) 9 (key "printShape") (.object 9) 2 (.normal (.object 8),device x) ∧
    Get call (device x) 9 (key "shape") (.object 9) 2 (.normal x,device x) ∧
    printShape call (device x) 9 = some (.normal x,device x)
  | .created _ => Created "__func" call
  | .arity .. =>
    let h := (ordinary (prepared "__func") "__gunc" 3).2
    Get call h 5 (key "length") (.object 5) 1 (.normal (num 0),h) ∧
    Get call h 7 (key "length") (.object 7) 1 (.normal (num 3),h)
  | .metadata form _ => Created form.localName call
  | .lineage =>
    let h := (ordinary (prepared "__func") "__gunc" 0).2
    Objects.Lineage.contains (prepared "__func") 5 1 = some true ∧ Objects.Lineage.contains h 7 1 = some true
  | .constructor .. => Probed .constructor hooks ∧
      own (final .constructor) 0 (key "constructor") = some Accessor.interceptor
  | .prototype n .. => Probed .prototype hooks ∧ Objects.Value.object 8 ≠ num n ∧
      Objects.Deletion.Removed (afterProbe .prototype) 1 (key "prototype")
        (.normal true,final .prototype) ∧ own (final .prototype) 1 (key "prototype") = none

theorem steps (call hooks p) : Program.steps call hooks p := by
  cases p with
  | inheritField _ _ _ => exact ⟨type_written ..,use_function ..⟩
  | noncallable x _ => exact ⟨⟨type_written ..,use_function ..⟩,(not_callable .declaration (string x)).2⟩
  | fallback _ n _ => exact non_object call (.number (.ofNat n))
  | method _ _ => exact use_method ..
  | created _ | metadata _ _ => exact created_shape ..
  | arity _ _ => exact ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl⟩
  | lineage => exact ⟨rfl,rfl⟩
  | constructor _ _ _ => exact ⟨probed ..,Accessor.cleanup.2.2⟩
  | prototype _ _ _ _ =>
    refine ⟨probed ..,?_,Accessor.cleanup.1,Accessor.cleanup.2.1⟩
    intro e; cases e

def Observed (p : Program) :=
  (∀ call hooks, p.steps call hooks) ∧ p.actual = p.required

theorem check_iff {p} : check p = true ↔ Observed p :=
  ⟨fun ok => ⟨fun a b => steps a b p,of_decide_eq_true ok⟩,fun ok => decide_eq_true ok.2⟩

theorem unique_count {p} (ok : Observed p) : p.actual.length = p.required.length :=
  congrArg List.length ok.2

end JsProof.Test262.FunctionNew
