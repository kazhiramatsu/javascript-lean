import Test262EvalStrictnessInner
import Test262WithEvalReference
import Test262FunctionNewRead

/-!
Eval entry preserves the current chain and receiver on a direct call. An indirect call starts from this realm's global records. Use the full HasBinding, unscopables and GetBindingValue paths for the with object. The projected ordinary prototype has no keys used by this closed grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

abbrev Record := Env.Record
abbrev Chain := List Record

def globalThis : V := .object 0
def withObject : V := .object 1
def evaluator : V := .object 3
def assertion : V := .object 4
def testcase : V := .object 5
def global := WithEval.globalScope
def withScope := WithEval.environment

structure Binding where
  frame : Nat
  name : String
  value : V

abbrev Memory := List Binding
abbrev Store := Objects.Heap Memory

def findCell (i : Nat) (name : String) : Memory → Option V
  | [] => none
  | b :: rest => if i = b.frame ∧ name = b.name then some b.value else findCell i name rest

def setCell (h : Store) (i : Nat) (name : String) (value : V) : Store :=
  {h with extra := ⟨i,name,value⟩ :: h.extra}

theorem read_after (h i name v) :
    findCell i name (setCell h i name v).extra = some v := by
  simp [setCell,findCell]

theorem untouched (h i j name other v) (disjoint : i ≠ j ∨ name ≠ other) :
    findCell i name (setCell h j other v).extra = findCell i name h.extra := by
  have different : ¬(i = j ∧ name = other) := by
    rintro ⟨rfl,rfl⟩
    cases disjoint with
    | inl h => exact h rfl
    | inr h => exact h rfl
  change (if i = j ∧ name = other then some v else _) = _
  rw [ite_eq_right different]

def context (name : String) (strict : Bool) : Env.Context Memory :=
  {WithEval.context Memory name strict with
    load := fun h i => findCell i name h.extra,
    store := fun h i v => some (.normal (),setCell h i name v)}

structure State where
  chain : Chain
  outer : Chain
  receiver : V
  heap : Store

def State.enter (s : State) (i : Nat) (direct : Bool) : State :=
  {s with
    chain := .frame i :: (if direct then s.chain else s.outer)
    receiver := if direct then s.receiver else globalThis}

def State.bind (s : State) (i : Nat) (name : String) (v : V) : State :=
  {s with heap := setCell s.heap i name v}

def State.frame (s : State) (i : Nat) : State :=
  {s with chain := .frame i :: s.chain}

def implicitThis (strict : Bool) : V := if strict then .undef else globalThis

def State.call (s : State) (i : Nat) (strict : Bool) : State :=
  {s.frame i with receiver := implicitThis strict}

theorem direct (s : State) (i) :
    (s.enter i true).chain = .frame i :: s.chain ∧
    (s.enter i true).receiver = s.receiver ∧ (s.enter i true).heap = s.heap :=
  ⟨rfl,rfl,rfl⟩

theorem indirect (s : State) (i) :
    (s.enter i false).chain = .frame i :: s.outer ∧
    (s.enter i false).receiver = globalThis ∧ (s.enter i false).heap = s.heap :=
  ⟨rfl,rfl,rfl⟩

def lookupValue (s : State) (strict : Bool) (name : String) :
    Option (Record × V × Store) := do
  let c := context name strict
  let (.normal (some r),h) ← Env.resolve c s.heap s.chain | none
  let (.normal (target,v),u) ← Env.read c h (some r) | none
  pure (target,v,u)

def Resolved (s : State) (strict : Bool) (name : String)
    (r : Record) (v : V) (u : Store) :=
  ∃ t, Env.Resolves (context name strict) s.heap s.chain (.normal (some r),t) ∧
    Env.read (context name strict) t (some r) = some (.normal (r,v),u)

theorem lookupValue_iff {s : State} {strict name r v u} :
    lookupValue s strict name = some (r,v,u) ↔ Resolved s strict name r v u := by
  constructor
  · intro ok
    obtain ⟨⟨found,t⟩,lookup,ok⟩ := unpack ok
    cases found with
    | normal target =>
      cases target with
      | none => cases ok
      | some found =>
        obtain ⟨⟨loaded,w⟩,get,ok⟩ := unpack ok
        cases loaded with
        | normal pair =>
          obtain ⟨owner,value⟩ := pair
          cases ok
          cases Env.retained get
          exact ⟨t,Env.resolve_iff.mp lookup,get⟩
        | _ => cases ok
    | _ => cases ok
  · rintro ⟨t,lookup,get⟩
    exact repack (Env.resolve_iff.mpr lookup) (repack get rfl)

def variableSlot (name : String) (value : V) := (key name,Descriptor.data value true true false)

def initial (globals props : List (Objects.Key × Descriptor)) : State :=
  let world : Object := {
    prototype := some 2
    properties := globals ++ [hidden "eval" evaluator true,variableSlot "assert" assertion]}
  let obj : Object := {prototype := some 2,properties := props}
  ⟨[global],[global],globalThis,⟨[world,obj,{},{},{},{},{}],[]⟩⟩

def State.slot (s : State) (name : String) : Option Descriptor := do
  (← s.heap.node 0).own (key name)

def State.update (s : State) (name : String) (v : V) : Option State := do
  let (.normal (),h) ← Env.write (context name false) s.heap global v | none
  pure {s with heap := h}

end JsProof.Test262.EvalScopes
