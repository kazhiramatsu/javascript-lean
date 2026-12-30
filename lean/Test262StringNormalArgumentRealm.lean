import Test262StringNormalMethod
import ObjectArrayJoin
import Test262StringSplitArray
import ObjectStringReplacePath

/-! Extend the same fresh realm with split, replace and join.
Intrinsic identities stay distinct and every method is resolved on
the actual receiver before its arguments are evaluated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalArgument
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
open StringNormalMethod (enter Entered entered fn)
open StringMethodLoan (Site)
open StringSplit (gate gated Gate fields computed Fields slots Dense dense)

def splitSite : Site := ⟨key "split",StringNormalMethod.initial.nodes.length⟩
def replaceSite : Site := ⟨key "replace",splitSite.id+1⟩
def joinSite : Site := ⟨key "join",replaceSite.id+1⟩

def initial : World :=
  let h := StringNormalMethod.initial
  let str := ((h.node origin).getD {}).put splitSite.key (link splitSite.id)
  let str := str.put replaceSite.key (link replaceSite.id)
  let arr := ((h.node 1).getD {}).put joinSite.key (link joinSite.id)
  let t := (h.setNode origin str).setNode 1 arr
  {t with nodes := t.nodes ++ [fn,fn,fn]}

theorem installed :
    StringNormalMethod.Available initial ∧
    StringEdition.Listed .split ∧ StringEdition.Listed .replace ∧
    StringMethodLoan.Resolved splitSite initial (.object origin) initial ∧
    StringMethodLoan.Resolved replaceSite initial (.object origin) initial ∧
    StringMethodLoan.Resolved joinSite initial (.object 1) initial :=
  ⟨StringNormalMethod.available_sound rfl,StringEdition.listed _,StringEdition.listed _,
    StringMethodLoan.resolved rfl,StringMethodLoan.resolved rfl,StringMethodLoan.resolved rfl⟩

def method (m : Site) (h : World) (v : Objects.Value) : Option World := do
  let (.normal f,t) ← m.lookup h v | none
  if f = m.value then some t else none

theorem found (hit : method m h v = some out) : StringMethodLoan.Resolved m h v out := by
  obtain ⟨_,call,tail⟩ := Assign.bind_some_iff.mp hit
  split at tail
  next f t =>
    split at tail
    next same =>
      subst f
      cases tail
      exact StringMethodLoan.resolved call
    next => cases tail
  next => cases tail

def joinOps : ArrayJoin.Ops State where
  base := ArraySearch.ordinary getter
    (fun h v => match v with
    | .object i => some (.normal i,h)
    | _ => none)
    (fun h v => match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none)
  text := Strings.toText ops

def join (h : World) (xs : List Text) (separator : Text) : Option (Text × World) := do
  let o ← Arrays.literal (some 1) (slots xs)
  let (i,t) := h.allocate o
  let u ← method joinSite t (.object i)
  let (.normal result,w) ← ArrayJoin.invoke joinOps u (.object i) (text separator)
    (xs.length+1) | none
  return (result,w)

def Joined (h : World) (xs : List Text) (separator result : Text) (w : World) :=
  ∃ o i t u work, Arrays.literal (some 1) (slots xs) = some o ∧ Dense o xs ∧
    h.allocate o = (i,t) ∧ h.node i = none ∧ t.node i = some o ∧
    StringMethodLoan.Resolved joinSite t (.object i) u ∧
    ArrayJoin.Executes joinOps u (.object i) (text separator) (.normal result,w) work

theorem joined (hit : join h xs sep = some (v,w)) : Joined h xs sep v w := by
  obtain ⟨o,made,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨u,read,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,called,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next =>
    cases done
    obtain ⟨n,run,_⟩ := ArrayJoin.invoke_iff.mp called
    exact ⟨o,_,_,u,n,made,dense made,rfl,h.allocate_fresh o,h.node_allocate o,found read,run⟩
  next => cases done

end JsProof.Test262.StringNormalArgument
