import Test262RegExpUnitCompare
import Test262RegExpMatchPattern
import Test262RegExpMatchFields

/-! A fresh literal can receive an explicit undefined constructor, a
constructor with a nullish species, or a shadowing flags property. An
object used as subject returns a previously bound string. Each helper
call creates its own local values on the preceding call's final heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchInput
open Objects
open Values (Text Datum)
open RegExpMatch
open StringScripts (World proto)
open RegExpMatchReject (put)
open SpeciesConstructor (ctorKey)

inductive Change where
  | constructor
  | species (isNull : Bool)
  | argument
  | flags (text : Text) (object : Bool)
  deriving Lean.ToExpr

def resultText (s : Text) : RegExpMatch.Fields :=
  [(Conversion.toStringKey,.method ⟨none,.give (.atom (.datum (.text s)))⟩)]

def fromObject (r : StringFlags.Realm) (i : ObjectId) (s : Text) : Option StringFlags.Realm := do
  if i = literalId then defineFlags r (resultText s) else none

def nullish (isNull : Bool) : Objects.Value :=
  if isNull then .primitive .null else .undef

def change (r : StringFlags.Realm) (id : ObjectId) : Change → Option StringFlags.Realm
  | .constructor => do
    let h ← put r.heap id ctorKey .undef
    return {r with heap := h}
  | .species isNull => do
    if resolve r.heap RegExpMatchReject.speciesKey then
      let (i,t) := r.heap.allocate (proto 0 [(StringMatchIterator.species,.fresh (nullish isNull))])
      let h ← put t id ctorKey (.object i)
      return {r with heap := h}
    none
  | .flags s false => StringFlags.define r id Strings.Protocol.flags (.data (.text s) false)
  | .flags s true => fromObject r id s
  | .argument => some r

theorem nullish_selected (ops : SpeciesConstructor.Ops StringScripts.State) (b : Bool) (h : World) :
    SpeciesConstructor.finish ops (nullish b) h = (.normal ops.intrinsic,h) := by cases b <;> rfl

theorem set_species {id : ObjectId} (ok : change r id (.species b) = some u) :
    Resolved r.heap RegExpMatchReject.speciesKey ∧ ∃ i t,
      r.heap.allocate (proto 0 [(StringMatchIterator.species,.fresh (nullish b))]) = (i,t) ∧
      r.heap.node i = none ∧ Objects.Set StringScripts.getter t id ctorKey (.object i)
        (.object id) 3 (.normal true,u.heap) := by
  rw [change] at ok
  split at ok
  next yes =>
    split at ok
    next i t pair =>
      obtain ⟨w,write,rest⟩ := Assign.bind_some_iff.mp ok
      cases rest
      have fresh := r.heap.allocate_fresh (proto 0 [(StringMatchIterator.species,.fresh (nullish b))])
      rw [pair] at fresh
      exact ⟨resolved yes,i,t,pair,fresh,RegExpMatchReject.written write⟩
  next => cases ok

def argument (h : World) (s : Text) : Change → Option (Objects.Value × World)
  | .argument => do
    let (i,t) ← fields h (resultText s)
    return (.object i,t)
  | _ => some (.primitive (.text s),h)

def setup (h : World) (x : Literal) (s : Text) (op : Change) :
    Option (Site Unit × Objects.Value) := do
  let (arg,t) ← argument h s op
  let (i,r) := StringFlags.create ⟨t,{}⟩ x.flags
  let w ← change r i op
  return (⟨w,some x.pattern,i,false,none⟩,arg)

def Prepared (h : World) (x : Literal) (s : Text) (op : Change) (site : Site Unit)
    (arg : Objects.Value) :=
  ∃ t i r, argument h s op = some (arg,t) ∧ StringFlags.create ⟨t,{}⟩ x.flags = (i,r) ∧
    t.node i = none ∧ r.heap.node i = some StringFlags.literal ∧
    StringFlags.original r.scope i = some x.flags ∧ change r i op = some site.realm ∧
    site = ⟨site.realm,some x.pattern,i,false,none⟩

theorem prepared (ok : setup h x s op = some (site,arg)) : Prepared h x s op site arg := by
  obtain ⟨⟨v,t⟩,eval,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,effect,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have fresh := StringFlags.fresh ⟨t,{}⟩ x.flags
  exact ⟨t,_,_,eval,rfl,fresh.1,fresh.2.1,fresh.2.2.1,effect,rfl⟩

end JsProof.Test262.RegExpMatchInput
