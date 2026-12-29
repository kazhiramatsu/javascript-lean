import Test262StrictCallerSites

set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller

def field : String → Option Field
  | "caller" => some (.restricted .caller)
  | "arguments" => some (.restricted .arguments)
  | "name" => some .ownName
  | _ => none

def leaf (c : Chain) : BoundInvocation.Input → Option Program
  | [.rc,.rp,.semi,.word "function",.word name,.lp,.rp,.lc,
     .word "return",.word owner,.dot,.word prop,.semi,.rc] => do
    return ⟨name,owner,← field prop,c.1,c.2⟩
  | _ => none

def parse (ts : Runtime.Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts && separated ts)
  let (chain,rest) ← root (ts.map Runtime.Token.lexeme)
  let p ← leaf chain rest
  guard p.admits
  return p

theorem parsed {ts : Runtime.Tokens} {p : Program} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ separated ts = true ∧ p.admits = true := by
  unfold parse at ok
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,next⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨valid,eq⟩ := DescriptorScripts.guard_then.mp rest
  cases eq
  exact ⟨(Bool.and_eq_true_iff.mp safe).1,(Bool.and_eq_true_iff.mp safe).2,valid⟩

end JsProof.Test262.StrictCaller
