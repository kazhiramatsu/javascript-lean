import Test262StringSplitInputsRealm

/-! Resolve the receiver and method before the argument expressions.
The protocol gate precedes receiver and separator conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)
open StringSplit (splitKey splitFn gate Gate gated fields Fields computed)

def call (p : Program) (row : Row) (h : World) : Option (List Text × World) := do
  guard ((subjectRef p).check h)
  let (.normal f,t) ← StringSplit.lookup h (text p.subject) splitKey | none
  guard (decide (f = splitFn))
  guard (resolve t (arguments p row))
  let sep := StringSplit.Separator.plain (delimiter p.subject row.separator)
  let u ← gate t (text p.subject) sep (count row.bound)
  let (.normal s,w) ← Strings.toText StringCalls.ops u (text p.subject) | none
  return (← fields s sep (count row.bound),w)

def Called (p : Program) (row : Row) (h : World) (result : List Text) (w : World) :=
  let sep := StringSplit.Separator.plain (delimiter p.subject row.separator)
  ∃ t u s, (subjectRef p).Read h ∧ StringEdition.Listed .split ∧
    StringSplit.Lookup h splitKey splitFn (text p.subject) t ∧ Resolved t (arguments p row) ∧
    Gate t (text p.subject) (count row.bound) sep u ∧
    Strings.Coerced StringCalls.ops u (text p.subject) .string StringScripts.codec.asText
      (.normal s,w) ∧ Text.Representable s ∧ Fields s sep (count row.bound) result

theorem called (ok : call p row h = some (xs,w)) : Called p row h xs w := by
  obtain ⟨_,read,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next f t =>
    obtain ⟨_,fn,c⟩ := Assign.bind_some_iff.mp b
    rw [of_decide_eq_true (GeneratorMeta.guarded fn)] at hit
    obtain ⟨_,args,d⟩ := Assign.bind_some_iff.mp c
    obtain ⟨u,gate,e⟩ := Assign.bind_some_iff.mp d
    obtain ⟨_,str,g⟩ := Assign.bind_some_iff.mp e
    split at g
    next s v =>
      obtain ⟨_,answer,done⟩ := Assign.bind_some_iff.mp g
      cases done
      exact ⟨t,u,s,Lookup.read (GeneratorMeta.guarded read),StringEdition.listed _,
        StringSplit.looked hit,resolved (GeneratorMeta.guarded args),gated gate,
        Strings.coerce_iff.mp str,Strings.representable str,computed answer⟩
    next => cases g
  next => cases b

theorem agrees (ok : Called p row h xs w) :
    Applied h (text p.subject) (.plain (delimiter p.subject row.separator)) (count row.bound) xs w := by
  obtain ⟨t,u,s,_,listed,found,_,pass,cast,size,answer⟩ := ok
  exact ⟨t,u,s,listed,found,pass,cast,size,answer⟩

end JsProof.Test262.StringSplitInputs
