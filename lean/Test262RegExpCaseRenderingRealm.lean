import Test262RegExpStringCoercion
import Test262StringLocaleRealm
import ObjectGlobalVar

/-! A primitive pattern and omitted flags select the built-in RegExp
constructor. Extend its realm with the selected String method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpCaseRendering
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings
open Strings.Casing (Direction)
open RegExpDisplay (Render Original)
open RegExpRecompile (Machine)
open RegExpReplacementRendering (compact grouped Admits admits attested)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)
open RegExpReplacementRendering (install named)
open BoxedBrand (link)

structure Target where
  locale : Bool
  direction : Direction
  deriving Lean.ToExpr

def Target.intrinsic : Target → StringGuard.Method
  | ⟨false,d⟩ => StringCase.method d
  | ⟨true,.lower⟩ => .localeLower
  | ⟨true,.upper⟩ => .localeUpper

def Target.name (k : Target) := k.intrinsic.name
def stringId := RegExpReplacementRendering.initial.heap.nodes.length
def fn := stringId + 1
def Target.site (k : Target) : StringMethodLoan.Site := ⟨key k.name,fn⟩
def variableKey := key "__reg"

def initial (k : Target) : Machine :=
  let m := RegExpReplacementRendering.initial
  let h := install m.heap globalId (key "String") (link stringId)
  let h := install h StringCalls.origin k.site.key (link fn)
  let ctor := StringScripts.proto functionPrototype
    [(key "prototype",.data (.object StringCalls.origin) false false false)]
  {m with heap := {h with nodes := h.nodes ++ [ctor,named k.name]}}

def path (k : Target) (i : ObjectId) : List Lookup :=
  [⟨globalId,variableKey,.object i⟩,⟨globalId,key "String",.object stringId⟩,
   ⟨stringId,key "prototype",.object StringCalls.origin⟩,
   ⟨StringCalls.origin,k.site.key,k.site.value⟩]

theorem omitted (ops : RegExpConstructor.Ops State) (h : World) :
    RegExpConstructor.Converted ops h .undef (.normal [],h) := rfl

def construct (k : Target) (s : Text) : Option (ObjectId × Machine) := do
  let m := initial k
  let h ← GlobalVar.introduce globalId m.heap variableKey
  let (i,u) ← RegExpRecompile.allocate {m with heap:=h} true ⟨s,[]⟩
  let t ← GlobalVar.place globalId u.heap variableKey (.object i)
  return (i,{u with heap:=t})

def Constructed (k : Target) (s : Text) (i : ObjectId) (m : Machine) :=
  ∃ h u, (∀ strict, GlobalVar.Introduced globalId strict (initial k).heap variableKey h) ∧
    RegExpRecompile.Allocated {(initial k) with heap := h} true ⟨s,[]⟩ i u ∧
    (∀ strict, GlobalVar.Placed globalId getter strict u.heap variableKey (.object i) m.heap) ∧
    m.slots = u.slots ∧
    ∀ (ops : RegExpConstructor.Ops State) (a : World),
      RegExpConstructor.Converted ops a .undef (.normal [],a)

theorem constructed (ok : construct k s = some (i,m)) : Constructed k s i m := by
  unfold construct at ok
  dsimp only at ok
  obtain ⟨h,decl,more⟩ := bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,alloc,placed⟩ := bind_some_iff.mp more
  obtain ⟨t,assign,tail⟩ := bind_some_iff.mp placed
  cases tail
  exact ⟨h,u,GlobalVar.introduced decl,RegExpRecompile.allocated alloc,
    GlobalVar.placed getter assign,rfl,omitted⟩

theorem slot (ok : Constructed k s i m) :
    ∃ p, m.slots i = some ⟨s,[],p⟩ ∧ RegExpRecompile.language.compile s [] = some p := by
  obtain ⟨_,_,_,alloc,_,same,_⟩ := ok
  obtain ⟨p,_,enter,_,stored⟩ := alloc.enters
  obtain ⟨_,_,_,_,_,compiled,_⟩ := enter.initialized
  rw [same]
  exact ⟨p,stored,compiled⟩

end JsProof.Test262.RegExpCaseRendering
