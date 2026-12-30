import Test262StringNormalArgumentRealm

/-! The lookup of the well-known symbol on the primitive pattern
must fall through before selecting ordinary split or replacement. -/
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

def splitJoin (h : World) (s sep binder : Text) : Option (Text × World) := do
  let t ← method splitSite h (text s)
  let u ← gate t (text s) (.plain (.text sep)) .undef
  let (.normal subject,z) ← Strings.toText ops u (text s) | none
  let xs ← fields subject (.plain (.text sep)) .undef
  join z xs binder

def SplitJoin (h : World) (s sep binder result : Text) (out : World) :=
  ∃ t u subject z xs, StringMethodLoan.Resolved splitSite h (text s) t ∧
    Gate t (text s) .undef (.plain (.text sep)) u ∧
    Strings.Coerced ops u (text s) .string ops.codec.asText (.normal subject,z) ∧
    Text.Representable subject ∧ Fields subject (.plain (.text sep)) .undef xs ∧
    Joined z xs binder result out

theorem splitJoined (hit : splitJoin h s sep binder = some (result,out)) :
    SplitJoin h s sep binder result out := by
  obtain ⟨t,read,tail⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨u,protocol,next⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,converted,more⟩ := Assign.bind_some_iff.mp next
  split at more
  next subject z =>
    obtain ⟨xs,parts,done⟩ := Assign.bind_some_iff.mp more
    exact ⟨t,u,subject,z,xs,found read,gated protocol,Strings.coerce_iff.mp converted,
      Strings.representable converted,computed parts,joined done⟩
  next => cases more

def request (s q r : Text) : Replacement.Request := ⟨.once,text s,text q,text r⟩

def replace (h : World) (s q r : Text) : Option (Text × World) := do
  let t ← method replaceSite h (text s)
  let result ← Replacement.dispatch .es2025 StringSplit.dispatch (request s q r) t
  let .normal value := result.result | none
  return (value,result.heap)

def Replaced (h : World) (s q r value : Text) (out : World) :=
  ∃ t trace, StringMethodLoan.Resolved replaceSite h (text s) t ∧
    Replacement.Dispatched .es2025 StringSplit.dispatch (request s q r) t trace ∧
    trace.result = .normal value ∧ trace.heap = out

theorem replaced (hit : replace h s q r = some (v,out)) : Replaced h s q r v out := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨trace,run,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next _ yes =>
    cases done
    exact ⟨t,trace,found read,Replacement.dispatch_iff.mp run,yes,rfl⟩
  next => cases done

end JsProof.Test262.StringNormalArgument
