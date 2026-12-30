import ObjectStringTrimPadding
import Test262StringTrimJoin
import Test262StringCodesArguments
import Test262RegExpSymbolCall
import ObjectGlobalVarWrite

/-! Extend the String factory realm with the trim intrinsic. Evaluate
all argument expressions before the first ToUint16 and preserve the
ordinary global variable as a data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSpaceTrim
open Objects
open Values (Text)
open StringScripts (World getter)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringTrim (locate located examine examined Trimmed)

def trim : StringMethodLoan.Site := ⟨key "trim",StringCodes.initial.nodes.length⟩

def initial : World :=
  let h := StringCodes.initial
  let s := ((h.node 13).getD {}).put trim.key (BoxedBrand.link trim.id)
  ((h.setNode 13 s).allocate (GeneratorMeta.fn 38 "trim" 0)).2

def arg (n : Nat) := StringCalls.Input.plain (StringCalls.Parser.datum (.number (.ofNat n)))

def factory (xs : List Nat) : StringCodes.Call := ⟨.units,xs.map arg⟩

def init (n : String) (xs : List Nat) : Option (Text × World) := do
  let h ← GlobalVar.introduce 34 initial (key n)
  let (.text s,t) ← StringCodes.invoke h (factory xs) | none
  let u ← GlobalVar.write 34 t (key n) .undef (.primitive (.text s))
  return (s,u)

def Ready (n : String) (xs : List Nat) (s : Text) (u : World) :=
  ∃ h t, (∀ strict, GlobalVar.Introduced 34 strict initial (key n) h) ∧
    StringCodes.Invoked h (factory xs) (.text s,t) ∧ Values.Text.Representable s ∧
    (∀ strict, GlobalVar.Assigned 34 getter strict t (key n) .undef (.primitive (.text s)) u)

theorem ready (ok : init n xs = some (s,u)) : Ready n xs s u := by
  obtain ⟨h,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  split at d
  next =>
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    cases f
    exact ⟨h,_,GlobalVar.introduced a,StringCodes.invoked c,
      StringCodes.normal_valid (StringCodes.invoked c),GlobalVar.assigned getter e⟩
  next => cases d

def binding (n : String) (s : Text) : RegExpMatch.Lookup := ⟨34,key n,.primitive (.text s)⟩

structure Row where
  first : Option Text
  rest : List StringPlus.Term
  want : Text
  deriving Lean.ToExpr

structure Program where
  name : String
  units : List Nat
  rows : List Row
  deriving Lean.ToExpr

end JsProof.Test262.StringSpaceTrim
