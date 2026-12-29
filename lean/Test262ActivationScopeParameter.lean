import Test262ActivationScopeStrict
import Test262FunctionReturnFrame
import Test262ScopeEvalInstantiation

/-!
A direct eval during parameter binding may publish a variable in the function's existing variable environment. The fresh parameter record, the eval record and the outer x remain distinct. The two admitted forms differ in when the property read occurs relative to the eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ActivationScope
open GeneratorMeta (V key ascii num str flag unpack repack)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Reader)
open ObjectBox (World put)
open CompoundEnv (referenceError referenceMatch)

open FunctionReturn (Frame)
open ScopeEval (instantiate Instantiated Place)
open AsyncFromSync (take textToken)

inductive Position where
  | computed | fallback
  deriving Lean.ToExpr, DecidableEq

structure Request where
  position : Position
  argument : Text
  outer : Text
  expected : Text
  deriving Lean.ToExpr

def inner : Reader Text := fun ts => do
  let (s,t) ← textToken (← take [.word "var",.word "x",.eq] ts)
  match t with
  | [] => some (s,[])
  | ⟨.semi,_⟩::tail => some (s,tail)
  | _ => none

def decode (argument : Text) := AnnexConflict.textArgument inner [argument]

theorem source (ok : decode argument = some s) :
    AnnexConflict.Decoded inner [argument] s := AnnexConflict.text_sound ok

/-- The fresh eval lexical environment and the parameter environment
precede the caller variable record. A binding already reserved by
FunctionDeclarationInstantiation participates even in a computed key. -/
def interval : ScopeEval.Interval := [[],["arguments","ignored"]]

theorem conflict :
    instantiate false interval "arguments" = .syntaxError ∧
    instantiate false interval "ignored" = .syntaxError ∧
    instantiate false interval "x" = .caller ∧
    instantiate true interval "x" = .isolated := ⟨rfl,rfl,rfl,rfl⟩

def text (s : Text) : V := .primitive (.text s)

def caller (strict : Bool) (outer : Text) : Frame :=
  ⟨strict,["ignored"],[.object 22],[],[("x",text outer)]⟩

def transfer (strict : Bool) (f : Frame) (s : Text) : Option (V × Frame) :=
  match instantiate strict interval "x" with
  | .caller => some (.undef,f.assign "x" (text s))
  | .isolated => some (.undef,f)
  | .syntaxError => none

theorem transferred (strict : Bool) (f : Frame) (s : Text) :
    Instantiated strict interval "x" (if strict then .isolated else .caller) ∧
    transfer strict f s = some (.undef,if strict then f else f.assign "x" (text s)) := by
  cases strict with
  | false => exact ⟨ScopeEval.instantiated false interval "x",rfl⟩
  | true => exact ⟨.isolated,rfl⟩

def literal : World := (ObjectBox.initial.allocate {prototype := some 0}).2

def field (h : World) (k : Objects.Key) : Option V := ObjectBox.read h 22 k

theorem lookup_order :
    DescriptorScripts.asKey .undef = some (key "undefined") ∧
    field literal (key "undefined") = some .undef ∧
    field literal (key "a") = some .undef := ⟨rfl,rfl,rfl⟩

inductive Action where
  | evaluated
  | read (k : Objects.Key)
  | bound

structure Transfer where
  frame : Frame
  events : List Action

def prepare (strict : Bool) (outer s : Text) (h : World) : Position → Option Transfer
  | .computed => do
    let (v,f) ← transfer strict (caller strict outer) s
    let k ← DescriptorScripts.asKey v
    let y ← field h k
    pure ⟨f.assign "ignored" y,[.evaluated,.read k,.bound]⟩
  | .fallback => do
    let y ← field h (key "a")
    let f := caller strict outer
    if GeneratorMeta.strict y .undef then
      let (v,g) ← transfer strict f s
      pure ⟨g.assign "ignored" v,[.read (key "a"),.evaluated,.bound]⟩
    else pure ⟨f.assign "ignored" y,[.read (key "a"),.bound]⟩

def Position.order : Position → List Action
  | .computed => [.evaluated,.read (key "undefined"),.bound]
  | .fallback => [.read (key "a"),.evaluated,.bound]

def expected (strict : Bool) (outer s : Text) (p : Position) : Transfer :=
  let f := caller strict outer
  let post := if strict then f else f.assign "x" (text s)
  ⟨post.assign "ignored" .undef,p.order⟩

theorem ordering (strict : Bool) (outer s : Text) (p : Position) :
    prepare strict outer s literal p = some (expected strict outer s p) := by
  cases p <;> cases strict <;> rfl

theorem isolation (strict : Bool) (outer s : Text) (p : Position) :
    let f := (expected strict outer s p).frame
    f.get "x" = some (text (if strict then outer else s)) ∧
      f.get "ignored" = some .undef ∧ FunctionReturn.fetch "x" f.captured = some (text outer) := by
  cases strict <;> exact ⟨rfl,rfl,rfl⟩

theorem skip_default (strict : Bool) (outer s : Text) (h : World)
    (read : field h (key "a") = some v) (defined : GeneratorMeta.strict v .undef = false) :
    prepare strict outer s h .fallback =
      some ⟨(caller strict outer).assign "ignored" v,[.read (key "a"),.bound]⟩ := by
  rw [prepare,read]
  dsimp only [Bind.bind,Option.bind]
  rw [defined]
  rfl

end JsProof.Test262.ActivationScope
