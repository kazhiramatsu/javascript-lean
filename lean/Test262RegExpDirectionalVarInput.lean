import Test262RegExpDirectional
import Test262StringBoundGlobalNames

/-! Global declarations precede evaluation. Store the var values
in the same ordinary global object as the fresh RegExp instances.
The additional table links each value with its parsed literal and
never supplies a value without a checked lookup in that heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpDirectionalVar
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId)
open StringBoundGlobal (place Placed placed)
open RegExpDirectional (Literal Frame Expected)
open PrimitiveHome (key)


inductive Init where
  | input (s : Text)
  | pattern (p : Literal)
  deriving Lean.ToExpr

inductive Cell where
  | input (s : Text)
  | pattern (p : Literal) (f : Frame)

def Cell.value : Cell → Objects.Value
  | .input s => .primitive (.text s)
  | .pattern _ f => .object f.id

def init (h : World) : Init → Option (Cell × World)
  | .input s => if Strings.allowed s then some (.input s,h) else none
  | .pattern p =>
    let (x,t) := RegExpDirectional.allocate p h
    some (.pattern p x,t)

inductive Evaluated (h : World) : Init → Cell → World → Prop where
  | input : Text.Representable s → Evaluated h (.input s) (.input s) h
  | pattern : RegExpDirectional.Allocated p h x t → Evaluated h (.pattern p) (.pattern p x) t

theorem evaluated (ok : init h e = some (v,t)) : Evaluated h e v t := by
  cases e with
  | input =>
    rw [init] at ok
    split at ok
    next yes => cases ok;exact .input (Strings.allowed_iff.mp yes)
    next => cases ok
  | pattern p => cases ok;exact .pattern (RegExpDirectional.allocated p h)

structure Env where
  heap : World
  cells : List (String × Cell) := []

def install (e : Env) (name : String) (ex : Init) : Option Env := do
  let (v,t) ← init e.heap ex
  let h ← place t (key name) v.value
  return ⟨h,(name,v)::e.cells⟩

def Installed (e : Env) (name : String) (ex : Init) (g : Env) :=
  ∃ v t, Evaluated e.heap ex v t ∧
    (∀ strict, Placed strict t (key name) v.value g.heap) ∧ g.cells = (name,v)::e.cells

theorem installed (ok : install e name ex = some g) : Installed e name ex g := by
  obtain ⟨⟨v,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,write,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨v,t,evaluated made,fun strict => placed write strict,rfl⟩

def Env.binding (e : Env) (name : String) :=
  (e.cells.find? (fun p => p.1 == name)).map Prod.snd

def Env.read (e : Env) (name : String) : Option Cell := do
  let v ← e.binding name
  guard (decide (search e.heap globalId (key name) 1 =
    some (some ⟨globalId,TopLevel.varProperty v.value⟩)))
  return v

def Observed (e : Env) (name : String) (v : Cell) :=
  e.binding name = some v ∧
    Get getter e.heap globalId (key name) (.object globalId) 1 (.normal v.value,e.heap)

theorem observed (ok : e.read name = some v) : Observed e name v := by
  obtain ⟨cell,b,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨b,_,search_iff.mpr (of_decide_eq_true (GeneratorMeta.guarded hit)),.data⟩

end JsProof.Test262.RegExpDirectionalVar
