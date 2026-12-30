import ObjectIntlTestOptionsFlags
import ObjectIntlEmptyOptionsFresh
import ObjectIntlResultField

/-!
ECMA-402 §§10.1.1 and 10.3.4. Locale data supplies a Boolean fallback.
An own property whose value is undefined uses it too, but still performs
an ordinary successful Get instead of a lookup on the empty receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorPunct
open Digits.Access (Walk walk literal plain peek)
open ArrayCallback (boolean)
open TestOptions (toBoolean)

inductive Language where
  | english | thai | japanese
  deriving Repr, DecidableEq, Lean.ToExpr

def Language.tag : Language → String
  | .english => "en"
  | .thai => "th"
  | .japanese => "ja"

def languages : List Language := [.english,.thai,.japanese]

abbrev Defaults := Language → Bool

def name := "ignorePunctuation"
def arg (v : Option Bool) := (v.map boolean).getD .undef
def bag (v : Option Bool) := literal [(name,arg v)]
def store (v : Option Bool) : Heap Unit := ⟨[{},bag v],()⟩

structure Supplied (v : Option Bool) : Prop where
  own : (bag v).own (Options.field name) = some (.fresh (arg v))
  order : ∀ call, Walk call (store v) 1 (bag v) (Options.names .collator)
  read : ∀ call, Get call (store v) 1 (Options.field name) (.object 1) 2
    (.normal (arg v),store v)
  converted : toBoolean (arg v) = v

theorem supplied (v : Option Bool) : Supplied v := by
  have own : (bag v).own (Options.field name) = some (.fresh (arg v)) := Object.own_put _ _ _
  refine ⟨own,fun call => walk call rfl rfl (plain _) _,?_,?_⟩
  · intro call
    exact ⟨_,.own (o:=bag v) rfl own,.data⟩
  · cases v with
    | none => rfl
    | some b => cases b <;> rfl

def selected (d : Defaults) (l : Language) (v : Option Bool) := v.getD (d l)
def Returned (b : Bool) := ResultField.Fresh name (some (boolean b))

structure Explicit (d : Defaults) (l : Language) (v : Bool) : Prop where
  input : Supplied (some v)
  selectedValue : selected d l (some v) = v
  output : Returned (selected d l (some v))

theorem explicit (d l v) : Explicit d l v := ⟨supplied _,rfl,ResultField.fresh ..⟩

def Missing (d : Defaults) (l : Language) (want : Bool) :=
  (∀ h : Heap Unit, EmptyOptions.Clean .collator h) ∧ selected d l none = want ∧ Returned want

theorem missing (d l) : Missing d l (d l) :=
  ⟨fun h => EmptyOptions.clean (by decide) h,rfl,ResultField.fresh ..⟩

theorem required {d l want} (h : Missing d l want) : d l = want := h.2.1

end JsProof.Objects.Intl.CollatorPunct
