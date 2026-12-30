import ObjectIntlOptionBoxMatching
import ObjectIntlEmptyOptionsFresh
import ObjectIntlFilterInputs

/-!
CanonicalizeLocaleList from null, omitted arguments, direct text, a
length-one indexed record, Arrays and the ordinary ToObject paths for
non-string primitives. Symbol() is evaluated twice in each pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleShapes
open Options (ascii)
open OptionBox (Specimen Format start ready)
open Canonical (collectInput Tags)
open Filter (Memory listAPI noArguments)
open Locales (text)
open ArrayCallback.Dense (buffer)
set_option exponentiation.threshold 4096

def identifier := ascii "en-US"
def tag := text identifier
def arrayObj (full : Bool) := buffer (some 5) (if full then [tag] else [])
def indexedObj := (Filter.record.put Assign.lengthKey (.fresh (ArrayCallback.indexValue 1))).put
  (Assign.indexKey 0) (.fresh tag)

inductive Item where
  | truth | fortyTwo | plain | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

def Item.source : Item → Specimen
  | .truth => .truth
  | .fortyTwo => .fortyTwo
  | .plain => .plain
  | .symbol => .symbol

def roster : List Item := [.truth,.fortyTwo,.plain,.symbol]

inductive Argument where
  | missing | direct | array (full : Bool) | indexed
  | value (p : Item) | wrapper (p : Item)
  deriving Repr, Lean.ToExpr, DecidableEq

def Argument.heap : Argument → Memory
  | .missing | .direct => noArguments
  | .array b => (noArguments.allocate (arrayObj b)).2
  | .indexed => (noArguments.allocate indexedObj).2
  | .value p => start false p.source 0
  | .wrapper p => ready false p.source 1

def Argument.input : Argument → Value
  | .missing => .undef
  | .direct => tag
  | .value p => p.source.value 0
  | .wrapper _ => .object 8
  | _ => .object noArguments.nodes.length

def Argument.finish : Argument → Memory
  | .direct => (noArguments.allocate (arrayObj true)).2
  | .value p => ready false p.source 0
  | a => a.heap

def Argument.locales : Argument → Tags
  | .direct | .indexed | .array true => [identifier]
  | _ => []

def request (a : Argument) := collectInput listAPI a.heap a.input

structure Captured (a : Argument) : Prop where
  collected : request a = some (.normal a.locales,a.finish)
  pristine : a.finish.node 0 = some {}
  normalized : ∀ t ∈ a.locales, Canonical.Admitted t t
  unboxed : ∀ p, a = .value p → OptionBox.Received false p.source 0
  boxed : ∀ p, a = .wrapper p → OptionBox.Received false p.source 1

theorem captured (a : Argument) : Captured a := by
  refine ⟨?_,?_,?_,fun _ _ => OptionBox.received ..,fun _ _ => OptionBox.received ..⟩
  · cases a with
    | array b => cases b <;> rfl
    | value p | wrapper p => cases p <;> rfl
    | _ => rfl
  · cases a with
    | value p | wrapper p => cases p <;> rfl
    | _ => rfl
  · have one : ∀ t ∈ [identifier], Canonical.Admitted t t := by
      intro t mem
      cases mem with
      | head => exact Canonical.accepted rfl
      | tail _ tail => cases tail
    have none : ∀ t ∈ ([] : Tags), Canonical.Admitted t t := by intro t mem; cases mem
    cases a with
    | array b => cases b <;> first | exact one | exact none
    | _ => first | exact one | exact none

theorem nullFails :
    collectInput listAPI noArguments (.primitive .null) = some (.typeError,noArguments) := rfl

theorem freshSymbol : Item.symbol.source.value 0 ≠ Item.symbol.source.value 1 := by
  intro eq;cases eq

end JsProof.Objects.Intl.LocaleShapes
