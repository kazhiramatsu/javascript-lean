import Test262TemporalMetadata

/-! Full Script grammar for one optional SameValue read followed by the
destructive three-argument property probe. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalMetadata
open Values

private def member (rev : List String) : Source.Tokens → Option (List String × Source.Tokens)
  | ⟨.dot,_,_⟩ :: ⟨.word key,_,_⟩ :: ts => member (key :: rev) ts
  | ⟨.comma,_,_⟩ :: ts => some (rev.reverse,ts)
  | _ => none

private def value : Source.Kind → Option Expected
  | .text t => some (.text t)
  | .decimal n => if n ≤ 2^53 then some (.number n) else none
  | _ => none

private def close : Source.Tokens → Option Source.Tokens
  | ⟨.rp,_,_⟩ :: ⟨.semi,_,_⟩ :: ts => some ts
  | ⟨.comma,_,_⟩ :: ⟨.text _,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.semi,_,_⟩ :: ts => some ts
  | _ => none

private def initial (root : String) : Source.Tokens → Option (Option Read × Source.Tokens)
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "sameValue",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (query,ts) := match ts with
      | ⟨.word "typeof",_,_⟩ :: xs => (true,xs)
      | xs => (false,xs)
    let ⟨.word name,_,_⟩ :: tail := ts | none
    guard (name = root)
    let (p,lit :: rest) ← member [name] tail | none
    return (some ⟨p,query,← value lit.kind⟩,← close rest)
  | ts => some (none,ts)

def parseWith (root : String) (ts : Source.Tokens) : Option Program := do
  let (first,tail) ← initial root ts
  let [s] ← Properties.parse tail | none
  return ⟨first,s⟩

def parse := parseWith "Temporal"

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Source.Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Source.lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.TemporalMetadata
