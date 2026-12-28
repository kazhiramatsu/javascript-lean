import Test262RegExpLabel
import Test262RegExpDotArray
import Test262RegExpSubstitutionRun
import ObjectStringDispatchReturn

/-! A fresh closed realm with ordinary String method lookup, inherited
symbol method, actual flag accessors and dynamic RegExpExec. Only the
receiver of the current call is reachable as a RegExp. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Objects
open Values (Text)
open StringScripts (State World proto boxPrototype)
open StringMatchIterator (builtinExec)
open PrimitiveHome (key)
open BoxedBrand (link)

def text (s : Text) := Objects.Value.primitive (.text s)
def ownerId := RegExpDot.initial.nodes.length

def site (all : Bool) : StringMethodLoan.Site :=
  if all then ⟨key "replaceAll",ownerId+1⟩ else ⟨key "replace",ownerId⟩

def initial : World :=
  let string := boxPrototype 13 [((site false).key,link (site false).id),
    ((site true).key,link (site true).id)]
  let h := RegExpDot.initial.setNode 13 string
  let fn := proto RegExpIterator.functionPrototype
  let t := (h.setNode StringFlags.replace fn).setNode builtinExec fn
  {t with nodes := t.nodes ++ [fn,fn]}

structure Frame where
  id : ObjectId
  source : Text
  flags : Text
  pattern : RegExpNames.Program

def Frame.slots (x : Frame) : RegExpNames.Slots := fun i =>
  if i = x.id then some x.pattern else none

def Frame.scope (x : Frame) : StringFlags.Scope := {slots := [(x.id,x.flags)]}

theorem original (x : Frame) :
    x.slots x.id = some x.pattern ∧ StringFlags.original x.scope x.id = some x.flags := by
  constructor
  · rw [Frame.slots,ite_eq_left rfl]
  · rw [StringFlags.original,Frame.scope,List.find?_cons]
    dsimp only
    rw [show (x.id == x.id) = true from Nat.beq_refl _]
    rfl

def native (x : Frame) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with getter := StringFlags.getter x.scope}

def library (x : Frame) : Objects.RegExpMatches.Ops State where
  exec := RegExpNames.dispatch (native x) x.slots builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun s => s.length + 2

theorem intrinsic {x : Frame}
    (found : RegExpExec.Read (library x).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x).exec h x.id s = some out ↔
      RegExpNames.Executed (native x) x.pattern t x.id s out := by
  dsimp only [library]
  rw [RegExpNames.dynamic (ops := native x) (fn := builtinExec) found (original x).1]
  exact RegExpNames.run_iff

def dispatch (x : Frame) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,r] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall (library x) h receiver subject r
    else none
  | _ => none

def protocol (x : Frame) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x}

end JsProof.Test262.RegExpTemplate

