import Test262LexicalDynamicState
import Test262ObjectBoxValues
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §§19.1.2–3, 21.1.2.10 and OrdinarySetWithOwnDescriptor. This projection retains the global Number reference and all three read-only data properties. The objects have their own descriptors, so no inherited property, accessor or coercion can participate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberGlobals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Calls Outcome)
open AnnexProperty (allowed permit)

abbrev Store := Heap Unit

inductive Binding where
  | infinity | nan
  deriving DecidableEq, Lean.ToExpr

def Binding.name : Binding → String
  | .infinity => "Infinity"
  | .nan => "NaN"

inductive Target where
  | global (name : Binding)
  | numberNaN
  deriving DecidableEq, Lean.ToExpr

def Target.base : Target → ObjectId
  | .global _ => 0
  | .numberNaN => 1

def Target.slot : Target → Objects.Key
  | .global n => key n.name
  | .numberNaN => key "NaN"

def Target.current : Target → V
  | .global .infinity => .primitive (.number .posInfinity)
  | .global .nan | .numberNaN => .primitive (.number .nan)

def globalObj : Object :=
  {properties := [(key "Infinity", .data (.primitive (.number .posInfinity)) false false false),
                  (key "NaN", .data (.primitive (.number .nan)) false false false),
                  (key "Number", .data (.object 1) true false true)]}

def numberObj : Object :=
  {properties := [(key "NaN", .data (.primitive (.number .nan)) false false false)]}

def initial : Store := ⟨[globalObj,numberObj],()⟩

theorem binding (x : Binding) :
    globalObj.own (key x.name) = some (.data (Target.global x).current false false false) := by
  cases x <;> rfl

theorem existing (x : Binding) :
    LexicalDynamic.declare globalObj (key x.name) false = some globalObj :=
  LexicalDynamic.declare_existing (binding x) false

def Resolves (call : Calls Unit) (h : Store) : Target → Prop
  | .global x => Objects.Search h 0 (key x.name) 1
      (some ⟨0,.data (Target.global x).current false false false⟩)
  | .numberNaN => Objects.Get call h 0 (key "Number") (.object 0) 1 (.normal (.object 1),h)

theorem resolves (call : Calls Unit) (x : Target) : Resolves call initial x := by
  cases x with
  | global n => exact .own (show initial.node 0 = some globalObj by rfl) (binding n)
  | numberNaN =>
    exact ⟨_,.own (show initial.node 0 = some globalObj by rfl)
      (show globalObj.own (key "Number") = some (.data (.object 1) true false true) by rfl),.data⟩

theorem locked (x : Target) :
    ∃ o, initial.node x.base = some o ∧
      o.own x.slot = some (.data x.current false false false) := by
  cases x with
  | global n => exact ⟨globalObj,rfl,binding n⟩
  | numberNaN => exact ⟨numberObj,rfl,rfl⟩

def Load (call : Calls Unit) (h : Store) (x : Target) (v : V) :=
  Resolves call h x ∧ Objects.Get call h x.base x.slot (.object x.base) 1 (.normal v,h)

theorem load (call : Calls Unit) (x : Target) : Load call initial x x.current := by
  obtain ⟨_,node,own⟩ := locked x
  exact ⟨resolves call x,_,.own node own,.data⟩

def report (strict : Bool) (v : V) (result : Outcome Unit Bool) : Outcome Unit V :=
  if strict then Objects.strictResult v result else result.map (fun _ => v)

def Write (call : Calls Unit) (h : Store) (strict : Bool) (x : Target) (v : V)
    (out : Outcome Unit V) :=
  ∃ result, Objects.Set call h x.base x.slot v (.object x.base) 1 result ∧
    report strict v result = out

theorem refused (call : Calls Unit) (x : Target) (rhs : V) :
    Objects.Set call initial x.base x.slot rhs (.object x.base) 1 (.normal false,initial) := by
  obtain ⟨_,node,own⟩ := locked x
  exact ⟨_,.own node own,.readonly⟩

theorem write_iff :
    Write call initial mode x rhs out ↔
      out = (if mode then .typeError else .normal rhs,initial) := by
  constructor
  · rintro ⟨_,step,rfl⟩
    have eq := (Objects.set_iff.mp step).symm.trans
      (Objects.set_iff.mp (refused call x rhs))
    cases eq; cases mode <;> rfl
  · rintro rfl
    exact ⟨_,refused call x rhs,by cases mode <;> rfl⟩

theorem preserved (ok : Write call initial mode x rhs (completion,after)) :
    after = initial ∧ ∀ y, Load call after y y.current := by
  have eq := write_iff.mp ok
  cases eq
  exact ⟨rfl,load call⟩

theorem sloppy (call : Calls Unit) (x : Target) (rhs : V) :
    Write call initial false x rhs (.normal rhs,initial) := write_iff.mpr rfl

theorem strict (call : Calls Unit) (x : Target) (rhs : V) :
    Write call initial true x rhs (.typeError,initial) := write_iff.mpr rfl

end JsProof.Test262.NumberGlobals
