import Test262NumericGlobalsRealm
import Test262CompoundArithmetic
import ObjectUpdate
import Test262LanguageWordsCells
import Test262DirectiveRead

/-!
Ordinary script-var properties, the receiver of a postfix write and the shared global isNaN conversion. Unsupported lookups and writes stop the run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentBinding
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open NumericGlobals (Store Local)

def global (full : Bool) (x y s : Objects.Value) : Env :=
  let g := (LanguageWords.installed (key "x") x).target.put (key "y") (varProperty y)
  ⟨if full then g.put (key "string") (varProperty s) else g,[]⟩

def heap (e : Env) : Store := ⟨[e.target],{}⟩

def nan : Objects.Value := .primitive (.number .nan)

def declarations (strict full : Bool) : Option Env := do
  let mode := TopLevel.Goal.script strict
  let x ← LanguageWords.empty.declare mode (key "x") .variable
  let y ← x.declare mode (key "y") .variable
  if full then y.declare mode (key "string") .variable else some y

def Initialized (strict full : Bool) (n : Nat) :=
    let mode := TopLevel.Goal.script strict
    let initial := global full .undef .undef .undef
    let start := global full (number n) .undef .undef
    declarations strict full = some initial ∧
    initial.assign mode (key "x") (number n) = some start ∧
    start.read mode (key "x") = some (number n) ∧
    start.read mode (key "y") = some .undef ∧
    LexicalDynamic.declare start.target (key "y") false = some start.target

theorem initialized (strict full : Bool) (n : Nat) : Initialized strict full n := by
  cases full <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Bare variable statements have no initializer. Even a previously
written value survives duplicate declaration instantiation. -/
theorem retained (strict full : Bool) (x y s : Objects.Value) :
    let e := global full x y s
    LexicalDynamic.declare e.target (key "y") false = some e.target ∧
    e.read (.script strict) (key "y") = some y := by
  cases full <;> exact ⟨rfl,rfl⟩

def actions (strict : Bool) : Update.Actions Local Key Key where
  resolve h := do
    let .object 0 := (TopLevel.Goal.script strict).thisValue 0 | none
    return (.normal (key "y"), h)
  read h k := do
    let (.normal v,t) ← get NumericGlobals.getter h 0 k (.object 0) 1 | none
    return (.normal (k,v),t)
  arithmetic := ⟨NumericGlobals.conversion,0,Compound.numeric,Compound.compute⟩
  sum := Compound.ArithmeticNumber.sum
  write h k v := do
    let (.normal true,t) ← set NumericGlobals.getter h 0 k v (.object 0) 1 | none
    return (.normal (),t)

def post : Update.Operation := ⟨.inc,.after⟩

def Updated (strict full : Bool) (n : Nat) :=
  let e := global full (number n) .undef .undef
  let t := global full (number n) nan .undef
  let k := key "y"
  Get NumericGlobals.getter (heap e) 0 k (.object 0) 1 (.normal .undef,heap e) ∧
  Update.toNumeric (actions strict) (heap e) .undef = some (.normal nan,heap e) ∧
  Update.adjust Compound.ArithmeticNumber.sum .inc nan = some nan ∧
  Objects.Set NumericGlobals.getter (heap e) 0 k nan (.object 0) 1 (.normal true,heap t) ∧
  Update.Executes (actions strict) post (heap e) (.normal nan,heap t) ∧
  t.read (.script strict) k = some nan ∧
  NumericGlobals.Invoked NumericGlobals.ops .nan (heap t) [nan] (.normal true,heap t)

theorem updated (strict full : Bool) (n : Nat) : Updated strict full n := by
  cases full <;> exact ⟨get_iff.mpr rfl,rfl,rfl,set_iff.mpr rfl,
    Update.run_iff.mp rfl,rfl,NumericGlobals.invoked_iff.mp rfl⟩

def Saved (strict : Bool) (n : Nat) (a b : Text) :=
  let mode := TopLevel.Goal.script strict
  let atValue := fun v => global true (number n) nan v
  let val := fun s => Objects.Value.primitive (.text s)
  let k := key "string"
  (atValue .undef).assign mode k (val a) = some (atValue (val a)) ∧
  (atValue (val a)).read mode k = some (val a) ∧
  (atValue (val a)).assign mode k (val b) = some (atValue (val b)) ∧
  (atValue (val b)).read mode k = some (val b) ∧
  (atValue (val b)).read mode (key "y") = some nan ∧
  (atValue (val b)).read mode (key "x") = some (number n)

theorem saved (strict : Bool) (n : Nat) (a b : Text) : Saved strict n a b :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CommentBinding
