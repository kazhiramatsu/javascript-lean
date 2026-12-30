import Test262AnnexAliasRun

/-! Complete Script. Reject calls of the member, computed access,
bindings and trailing statements. Identifiers are a finite ASCII set. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.AnnexAlias
open Objects
open JsProof.Test262.Properties

abbrev lexAll := Values.Source.lexAll

def reference : String → String → Option Reference
  | "String", "trimStart" => some ⟨.start,false⟩
  | "String", "trimEnd" => some ⟨.finish,false⟩
  | "Date", "toUTCString" => some ⟨.utc,false⟩
  | "String", "trimLeft" => some ⟨.start,true⟩
  | "String", "trimRight" => some ⟨.finish,true⟩
  | "Date", "toGMTString" => some ⟨.utc,true⟩
  | _, _ => none

theorem round_trip (r : Reference) : reference r.fn.root r.key = some r := by
  obtain ⟨i,k⟩ := r
  cases i <;> cases k <;> rfl

def parse (ts : Values.Source.Tokens) : Option Program := do
  let [.word "assert",.dot,.word "sameValue",.lp,
       .word a,.dot,.word "prototype",.dot,.word b,.comma,
       .word c,.dot,.word "prototype",.dot,.word d,.rp,.semi] :=
    ts.map Values.Source.Token.kind | none
  return ⟨← reference a b, ← reference c d⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass_cut {src header body : String} {ts : Values.Source.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨ts,program,lexed bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.AnnexAlias
