import Test262RegExpCoercionValue
import ObjectRegExpInputRules

/-! A pristine intrinsic RegExp, one optional hoisted variable, and
the realm-local SyntaxError chain. Evaluate the bindings and both
argument expressions before entering the constructor. No matcher or
expected property contributes any value to an argument expression. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCoercion
open Objects
open StringScripts (World State)
open StringSplitOrder (Methods)
open RegExpIterator (globalId functionPrototype symbolId)
open RegExpMatch (Lookup)
open RegExpInvalid (constructor origin)
open PrimitiveHome (key)

structure Invocation where
  pattern : Argument
  flags : Argument
  deriving Lean.ToExpr, Repr

def Invocation.declaration (x : Invocation) : RegExpUndefined.Form :=
  match x.pattern,x.flags with
  | .absent (.hoisted name),_ | _,.absent (.hoisted name) => .hoisted name
  | _,_ => .omitted

def errorCtor := RegExpSource.initial.heap.nodes.length
def errorPrototype := errorCtor+1
def syntaxCtor := errorCtor+2
def syntaxPrototype := errorCtor+3

def initial (x : Invocation) : World :=
  let h := (RegExpUndefined.initial x.declaration).heap
  let global := (h.node globalId).getD {}
  let root := (global.put (key "SyntaxError") (BoxedBrand.link syntaxCtor)).put
    (key "Test262Error") (BoxedBrand.link 5)
  let slots := [constructor functionPrototype errorPrototype,origin 0 errorCtor,
    constructor errorCtor syntaxPrototype,origin errorPrototype syntaxCtor]
  let sym := (h.node symbolId).getD {}
  let token := sym.put (key "toPrimitive") (.data (.symbol Symbols.Constant.toPrimitive.id) false false false)
  let t := (h.setNode globalId root).setNode symbolId token
  {t with nodes := t.nodes ++ slots}

def syntaxName : Lookup := ⟨globalId,key "SyntaxError",.object syntaxCtor⟩
def syntaxPath := [syntaxName,⟨syntaxCtor,key "prototype",.object syntaxPrototype⟩]

def ops (ms : Methods) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps {} 0 none with
    strings := StringSplitOrder.ops ms
    original := fun _ => none
    accepts := fun s f => (RegExpModifier.compile ⟨s,some f⟩).isSome}

structure Entry where
  pattern : Objects.Value
  flags : Objects.Value
  heap : World
  methods : Methods

def available := RegExpModifier.ctorName :: RegExpMatch.symbol "toPrimitive" Symbols.Constant.toPrimitive.id

def prepare (x : Invocation) : Option Entry :=
  let h := initial x
  if RegExpMatch.resolve h available then do
    let (p,t,ms) ← load h [] x.pattern
    let (f,u,more) ← load t ms x.flags
    return ⟨p,f,u,more⟩
  else none

def Prepared (x : Invocation) (a : Entry) :=
  RegExpMatch.Resolved (initial x) available ∧
  ∃ t ms, Loaded (initial x) [] x.pattern a.pattern t ms ∧
    Loaded t ms x.flags a.flags a.heap a.methods

theorem prepared (ok : prepare x = some a) : Prepared x a := by
  unfold prepare at ok
  dsimp only at ok
  split at ok
  next found =>
    obtain ⟨⟨p,t,ms⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨f,u,more⟩,second,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨RegExpMatch.resolved found,t,ms,loaded first,loaded second⟩
  next => cases ok

def Entry.run (a : Entry) :=
  RegExpInputs.run (ops a.methods) syntaxPrototype a.pattern a.flags a.heap

def Entered (a : Entry) := RegExpInputs.Ran (ops a.methods) syntaxPrototype a.pattern a.flags a.heap

theorem entered {a : Entry} : a.run = some out ↔ Entered a out := RegExpInputs.run_iff

theorem bypass {A : Type} (hit : Entered a (.throwValue e,t))
    (next : RegExpMatchAll.Matcher → World → Option (Outcome State A)) :
    Outcome.after a.run next = some (.throwValue e,t) :=
  RegExpInputs.interrupted hit next

end JsProof.Test262.RegExpCoercion
