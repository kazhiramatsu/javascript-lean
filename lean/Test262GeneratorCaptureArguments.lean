import Test262GeneratorEnter
import ObjectArguments

/-!
FunctionDeclarationInstantiation steps 15–27 in ECMA-262 (2025).
The outer args cell is assigned from the parameter record before
introducing either a hoisted function or an uninitialized lexical
binding named arguments. A non-simple parameter list never provides
a mapped arguments object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open GeneratorEnter (calls)

inductive Shadow where
  | hoisted
  | lexical
  deriving Repr, Lean.ToExpr, DecidableEq

structure ArgumentsCase where
  generator : Bool
  declaration : Bool
  localName : Shadow
  kind : Text
  size : Nat
  deriving Repr, Lean.ToExpr

def needed (lexicalThis namedParam paramExpressions fn lex : Bool) :=
  !(lexicalThis || namedParam || (!paramExpressions && (fn || lex)))

theorem expression_wins (fn lex : Bool) :
    needed false false true fn lex = true := rfl

theorem shadowing (k : Shadow) :
    let f := decide (k = .hoisted)
    let l := decide (k = .lexical)
    needed false false true f l = true ∧ needed false false false f l = false := by
  cases k <;> exact ⟨rfl,rfl⟩

namespace Captured

inductive Local where
  | uninitialized
  | initialized (v : V)
  deriving Repr, DecidableEq

structure Cells where
  arguments : ObjectId
  x : V
  localCell : Local

abbrev World := Heap Cells
def binding := key "args"
def global := 1
def id := 3

def object (x : V) : Object :=
  {prototype := some 0,properties := [(binding,.data x true true false)]}

def begin : World :=
  {nodes := [{},object .undef,{}], extra:=⟨id,.undef,.uninitialized⟩}

def copy (h : World) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set calls h global binding v (.object global) 1 | none
  return {t with extra:={t.extra with x:=v}}

def provide (xs : List V) :=
  begin.allocate (Arguments.visible 0 xs)

theorem provided (xs : List V) (call : Calls Cells) :
    let p := provide xs
    p.1 = id ∧ begin.node p.1 = none ∧ p.2.node p.1 = some (Arguments.visible 0 xs) ∧
      Get call p.2 p.1 (key "length") (.object p.1) 1 (.normal (num xs.length),p.2) := by
  refine ⟨rfl,begin.allocate_fresh _,begin.node_allocate _,?_⟩
  exact ⟨_,.own (begin.node_allocate _) (Arguments.initial_length _ _),.data⟩

theorem saved (xs : List V) :
    let h := (provide xs).2
    let v := Objects.Value.object id
    let u := h.setNode global (object v)
    Objects.Set calls h global binding v (.object global) 1 (.normal true,u) ∧
      copy h v = some {u with extra:={u.extra with x:=v}} := by
  exact ⟨set_iff.mpr rfl,rfl⟩

def shadow (h : World) : Shadow → World
  | .lexical => h
  | .hoisted =>
    let (fn,t) := h.allocate {prototype:=some 0}
    {t with extra:={t.extra with localCell:=.initialized (.object fn)}}

def instantiate (k : Shadow) : Option World := do
  guard (needed false false true (decide (k = .hoisted)) (decide (k = .lexical)))
  let (i,h) := provide []
  let t ← copy h (.object i)
  return shadow t k

def runBody (h : World) : Option World :=
  match h.extra.localCell with
  | .uninitialized => some {h with extra:={h.extra with localCell:=.initialized .undef}}
  | .initialized _ => some h

def live (k : Shadow) : Local :=
  match k with
  | .lexical => .uninitialized
  | .hoisted => .initialized (.object 4)

theorem prepared (k : Shadow) :
    ∃ h, instantiate k = some h ∧ h.extra.x = .object id ∧
      h.extra.localCell = live k ∧ h.node id = some (Arguments.visible 0 []) ∧
      Get calls h global binding (.object global) 1 (.normal (.object id),h) := by
  cases k <;> exact ⟨_,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩

def finished (k : Shadow) : Local :=
  match k with
  | .lexical => .initialized .undef
  | .hoisted => .initialized (.object 4)

def run (generator : Bool) (k : Shadow) : Option World := do
  let h ← instantiate k
  GeneratorEnter.run generator runBody h

structure Preserved (k : Shadow) (h : World) : Prop where
  param : h.extra.arguments = id ∧ h.extra.x = .object id
  body : h.extra.localCell = finished k
  capt : Get calls h global binding (.object global) 1 (.normal (.object id),h)
  object : h.node id = some (Arguments.visible 0 [])
  length : Get calls h id (key "length") (.object id) 1 (.normal (num 0),h)

theorem retained (g : Bool) (k : Shadow) : ∃ u, run g k = some u ∧ Preserved k u := by
  cases g <;> cases k <;> exact ⟨_,rfl,⟨⟨rfl,rfl⟩,rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩⟩

theorem resumed {g k u} (ok : run g k = some u) :
    ∃ h, instantiate k = some h ∧ GeneratorEnter.Ran runBody h g u := by
  obtain ⟨h,init,finish⟩ := unpack ok
  exact ⟨h,init,GeneratorEnter.ran finish⟩

/-- The non-callable Arguments exotic object is the only permitted
target. A function whose own length also happens to be zero cannot
satisfy this predicate. -/
def observe (h : World) : Option (V × V) := do
  let (.normal (.object i),t) ← Objects.get calls h global binding (.object global) 1 | none
  guard (decide (i = t.extra.arguments))
  let (.normal value,_) ← Objects.get calls t i (key "length") (.object i) 1 | none
  return (str "object",value)

theorem observed {k h} (live : Preserved k h) :
    observe h = some (str "object",num 0) := by
  rw [observe,get_iff.mp live.capt]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [live.param.1]
  change (do
    let (.normal value,_) ← Objects.get calls h id (key "length") (.object id) 1 | none
    return (str "object",value)) = _
  rw [get_iff.mp live.length]
  rfl

def answer (p : ArgumentsCase) : V × V := (.primitive (.text p.kind),num p.size)

def Checks (p : ArgumentsCase) :=
  ∃ h u, instantiate p.localName = some h ∧ GeneratorEnter.Ran runBody h p.generator u ∧
    Preserved p.localName u ∧ observe u = some (answer p)

def check (p : ArgumentsCase) :=
  decide ((run p.generator p.localName).bind observe = some (answer p))

theorem checked {p : ArgumentsCase} (ok : check p = true) : Checks p := by
  obtain ⟨u,evaluated,keep⟩ := retained p.generator p.localName
  obtain ⟨h,init,run⟩ := resumed evaluated
  rw [check,decide_eq_true_eq] at ok
  have yes := ok
  rw [evaluated] at yes
  exact ⟨h,u,init,run,keep,yes⟩

end Captured
end JsProof.Test262.GeneratorCapture
