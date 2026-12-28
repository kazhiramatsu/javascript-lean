import Test262RegExpBehindCall
import Test262StringCallArgument

/-! Install slice beside match. The only value leaving a successful
substring operation is the newly selected text. No preceding units
from the original literal reach a later matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Objects
open Values (Text)
open RegExpTemplate (text)
open StringScripts (World proto)
open StringCalls (ops)

def sliceMethod : StringCalls.Method := .position (.span .slice)
def sliceSite : StringMethodLoan.Site := ⟨sliceMethod.key,RegExpNameMatch.initial.nodes.length⟩

def initial : World :=
  let h := RegExpNameMatch.initial
  let o := ((h.node 13).getD {}).put sliceSite.key (BoxedBrand.link sliceSite.id)
  ((h.setNode 13 o).allocate (proto RegExpIterator.functionPrototype)).2

def plan (s : Text) (n : Nat) :=
  sliceMethod.plan (text s) [.primitive (.number (.ofNat n))]

structure Base where
  units : Text
  offset : Option Nat
  deriving Lean.ToExpr

def subject (b : Base) (h : World) : Option (Text × World) := do
  match b.offset with
  | none => return (b.units,h)
  | some n =>
    let w ← StringTrim.locate sliceSite h (text b.units)
    let out ← (plan b.units n).run ops w
    let .normal (.text s) := out.result | none
    return (s,out.heap)

inductive Evaluated (b : Base) (h : World) : Text → World → Prop where
  | direct : b.offset = none → Evaluated b h b.units h
  | slice : b.offset = some n → StringMethodLoan.Resolved sliceSite h (text b.units) w →
      Strings.Executes ops w (plan b.units n) out →
      Strings.Effects ops w out.events out.result out.heap →
      out.result = .normal (.text s) → Evaluated b h s out.heap

theorem evaluated (ok : subject b h = some (s,t)) : Evaluated b h s t := by
  dsimp only [subject] at ok
  split at ok
  next no => cases ok;exact .direct no
  next n eq =>
    obtain ⟨w,found,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨out,ran,last⟩ := Assign.bind_some_iff.mp more
    split at last
    next spec =>
      cases last
      have exec := Strings.run_iff.mp ran
      exact .slice eq (StringTrim.located found) exec (Strings.effects exec) spec
    next => cases last

end JsProof.Test262.RegExpBehind
