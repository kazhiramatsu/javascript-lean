import Test262StringNormalize
import Test262RegExpCursorStoreEnvironment
import Test262RegExpFactoryStep
import ObjectGlobalFunction

/-! A fresh realm in which String.prototype owns the standard
normalize function. The outer function is really bound and the
"in" guard succeeds through an ordinary property search. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)

def globalId := StringNormalize.initial.nodes.length
def stringCtor := globalId+1
def rangeCtor := globalId+2
def rangeProto := globalId+3
def fnProto := globalId+4

def initial : World :=
  let h := StringNormalize.initial
  let root := proto 0 [(key "String",link stringCtor),(key "RangeError",link rangeCtor)]
  let ctor := proto fnProto [(key "prototype",.data (.object origin) false false false)]
  let range := proto fnProto [(key "prototype",.data (.object rangeProto) false false false)]
  let protoRange := proto 0 [(key "constructor",link rangeCtor)]
  {h with nodes := h.nodes ++ [root,ctor,range,protoRange,proto 0]}

def fn := proto fnProto
def path : List Lookup :=
  [⟨globalId,key "String",.object stringCtor⟩,⟨stringCtor,key "prototype",.object origin⟩]
def binding (name : String) (j : ObjectId) : Lookup := ⟨globalId,key name,.object j⟩

def available (h : World) :=
  resolve h path &&
    decide (Objects.search h origin site.key 3 = some (some ⟨origin,link site.id⟩))

def Available (h : World) :=
  StringGuard.Listed .normalize ∧ Resolved h path ∧
    Search h origin site.key 3 (some ⟨origin,link site.id⟩)

theorem available_sound (ok : available h = true) : Available h := by
  obtain ⟨read,found⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨StringGuard.listed _,resolved read,search_iff.mpr (of_decide_eq_true found)⟩

theorem present : Available initial := available_sound rfl

def enter (h : World) (name : String) : Option World := do
  let (j,u) := h.allocate fn
  let t ← GlobalVar.bindFunction globalId u (key name) j
  if available t && (binding name j).check t then some t else none

def Entered (h : World) (name : String) (t : World) :=
  ∃ j u, h.node j = none ∧ h.allocate fn = (j,u) ∧
    GlobalVar.FunctionBound globalId getter u (key name) j t ∧ Available t ∧
    (binding name j).Read t

theorem entered (ok : enter h name = some t) : Entered h name t := by
  obtain ⟨out,decl,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next yes =>
    cases done
    obtain ⟨test,name⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨_,_,h.allocate_fresh fn,rfl,GlobalVar.functionBound getter decl,available_sound test,
      Lookup.read name⟩
  next => cases done

def invoke (h : World) (v : Objects.Value) (arg : Option Objects.Value) (expected : Text) :
    Option World := do
  let (.normal method,t) ← site.lookup h v | none
  if method = site.value then
    let (.ok value,z) ← Normalization.run 8 ops t v arg | none
    if value = expected then some z else none
  else none

def Invoked (h : World) (v : Objects.Value) (arg : Option Objects.Value)
    (expected : Text) (out : World) :=
  ∃ t, StringMethodLoan.Resolved site h v t ∧ Normalization.Normal ops t v arg expected out

theorem invoked (ok : invoke h v arg expected = some out) : Invoked h v arg expected out := by
  obtain ⟨_,lookup,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next method t =>
    split at more
    next eq =>
      subst method
      obtain ⟨_,run,done⟩ := Assign.bind_some_iff.mp more
      split at done
      next value z =>
        split at done
        next same =>
          cases done
          subst expected
          exact ⟨_,StringMethodLoan.resolved lookup,Normalization.sound run⟩
        next => cases done
      next => cases done
    next => cases more
  next => cases more

end JsProof.Test262.StringNormalMethod
