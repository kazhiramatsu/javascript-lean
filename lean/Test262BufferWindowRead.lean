import Test262BufferWindowTerms

/-!
Use literal order only to choose a candidate. Every accepted lexeme must also appear in the corresponding generated grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
namespace Read

def numbers : Tokens → List Nat
  | [] => []
  | ⟨.number n,_⟩ :: ts => n :: numbers ts
  | _ :: ts => numbers ts

def has (x : String) (ts : Tokens) : Bool := ts.any (fun t => decide (t.lexeme = .word x))

def hint (ts : Tokens) : Option Program := do
  let ns := numbers ts
  if has "speciesConstructor" ts then
    let [n,a,z] := ns | none
    return .species n a z
  if has "detached" ts then
    let [a,z,n] := ns | none
    return .detach true n a z
  if has "objEnd" ts then
    let [n,a,z] := ns | none
    return .detach false n a z
  let n::m::0::_::1::rest := ns | none
  if has "expectContents" ts then
    let k::v::0::other := rest.reverse | none
    return .modify n m other.reverse v k
  if has "startResizeTo" ts then
    let x::y::a::z::tail := rest | none
    let 0::r::d::_::l::_::obs::values := tail.reverse | none
    return .change ⟨n,m,x,y,a,z,values.reverse,obs⟩ (some ⟨l,d,r⟩)
  let x::a::y::z::tail := rest | none
  let obs::values := tail.reverse | none
  return .change ⟨n,m,x,y,a,z,values.reverse,obs⟩ none

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.hint ts
  let [] ← BufferBrand.Read.take false (Read.terms p) ts | none
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at ok
  obtain ⟨a,_,b⟩ := GeneratorMeta.unpack ok
  obtain ⟨t,consumed,done⟩ := GeneratorMeta.unpack b
  cases t with
  | cons => cases done
  | nil =>
    have eq : some a = some p := done
    cases eq
    have closed := BufferBrand.Read.consumed consumed
    rw [List.map_nil,List.append_nil] at closed
    exact closed

end JsProof.Test262.BufferWindow
