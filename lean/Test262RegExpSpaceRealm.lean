import ObjectRegExpSpace
import Test262RegExpSweepBindings
import Test262RegExpNameCreate
import Test262RegExpTemplateCall
import Test262StringIndexLoopRealm

/-! A static String.fromCharCode site in the same projected realm
as the RegExp replacement intrinsics. Script var cells are a separate
projection. No closure, dynamic global access or method replacement
can observe the split. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSpace
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSweep (declare declared Bound vacant vacant_bound Read Written Declared)
open TopLevel (Env globalWrite)
open PrimitiveHome (key)
open BoxedBrand (link)

def charId := RegExpTemplate.initial.nodes.length
def stringId := charId + 1
def global := ((RegExpTemplate.initial.node globalId).getD {}).put (key "String") (link stringId)
def initial : World :=
  let h := RegExpTemplate.initial.setNode globalId global
  let t := (h.allocate (proto functionPrototype)).2
  (t.allocate (proto functionPrototype [(StringIndexLoop.staticKey,link charId)])).2

def charPath : List RegExpMatch.Lookup :=
  [⟨globalId,key "String",.object stringId⟩,⟨stringId,StringIndexLoop.staticKey,.object charId⟩]

theorem installed :
    initial.node globalId = some global ∧ RegExpMatch.Resolved initial charPath ∧
    StringIndexLoop.Listed :=
  ⟨rfl,RegExpMatch.resolved rfl,StringIndexLoop.listed⟩

structure Source where
  name : String
  unit : Nat
  deriving Lean.ToExpr

def start : Env := ⟨global,[]⟩

def Source.ready (a : Source) :=
  Realm.scriptIdentifier a.name && decide (a.unit < 65536) &&
    match declare [key a.name] start with
    | some e => vacant e (key a.name)
    | none => false

def Source.Generated (a : Source) :=
  Realm.scriptIdentifier a.name = true ∧ RegExpMatch.Resolved initial charPath ∧
    Strings.Series.Singleton a.unit ∧ ∃ e t, Declared [key a.name] start e ∧
      Written e (key a.name) (text [a.unit]) t ∧ Read t (key a.name) (text [a.unit])

theorem generated {a : Source} (ok : a.ready = true) : a.Generated := by
  obtain ⟨ok,setup⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨safe,size⟩ := Bool.and_eq_true_iff.mp ok
  split at setup
  next e decl =>
    obtain ⟨step,held⟩ := (vacant_bound setup).write (text [a.unit])
    exact ⟨safe,installed.2.1,Strings.Series.single (of_decide_eq_true size),
      e,_,declared decl,step,held.read⟩
  next => cases setup

end JsProof.Test262.RegExpSpace
