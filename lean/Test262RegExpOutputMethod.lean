import Test262RegExpOutputDispatch

/-! Observe the actual match array. The zero element is an ordinary
Get. Stringification requires the inherited method, its internal Get
of join and the successful join over the same object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpTemplate (text)

def site : StringMethodLoan.Site := ⟨Conversion.toStringKey,stringId⟩

structure Stringified (h : World) (i : ObjectId) (s : Text) (t : World) : Prop where
  entered : ∃ w u o cost,
    StringMethodLoan.Resolved site h (.object i) w ∧
    ArrayJoin.Stringifies dispatch w (.object i) (.normal (text s),t) ∧
    Get getter w i ArrayJoin.joinKey (.object i) w.nodes.length (.normal (.object joinId),u) ∧
    u.node i = some o ∧
    ArrayJoin.Executes StringCalls.joinOps u (.object i) .undef (.normal s,t) cost ∧
    cost ≤ o.properties.length

def render (h : World) (i : ObjectId) : Option (Text × World) := do
  let w ← StringTrim.locate site h (.object i)
  let (.normal (.primitive (.text s)),t) ← ArrayJoin.stringify dispatch w (.object i) | none
  return (s,t)

theorem rendered (ok : render h i = some (s,t)) : Stringified h i s t := by
  obtain ⟨w,read,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨result,ran,done⟩ := Assign.bind_some_iff.mp more
  split at done
  next =>
    cases done
    have performed := ArrayJoin.stringify_iff.mp ran
    cases performed with
    | dispatch boxed picked called =>
      cases boxed
      obtain ⟨eq,value,o,cost,same,node,steps,limit⟩ := only_join called
      cases eq
      cases same
      exact ⟨_,_,o,cost,StringTrim.located read,ArrayJoin.stringify_iff.mp ran,
        get_iff.mpr picked,node,steps,limit⟩
  next => cases done

def first (h : World) (i : ObjectId) : Option (Text × World) := do
  let (.normal (.primitive (.text s)),t) ← get getter h i RegExpExec.zeroKey (.object i) 3 | none
  return (s,t)

theorem element (ok : first h i = some (s,t)) :
    Get getter h i RegExpExec.zeroKey (.object i) 3 (.normal (text s),t) := by
  obtain ⟨result,hit,last⟩ := Assign.bind_some_iff.mp ok
  split at last
  next => cases last;exact get_iff.mpr hit
  next => cases last

end JsProof.Test262.RegExpOutput
