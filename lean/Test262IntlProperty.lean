import Test262IntlAPI
import Test262TemporalProperty

/-!
Descriptors for Intl constructors, namespace functions and ordinary
methods. Optional typeof and SameValue assertions precede the
propertyHelper writes. Only the receiver path and key select the
signature, so a wrong expected arity cannot redirect lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlProperty
open Values Properties

abbrev Tokens := Source.Tokens
abbrev lexAll := Source.lexAll
abbrev Program := TemporalMetadata.Program

def family : List String → String → Table
  | ["Intl"], _ => IntlAPI.constructors ++ IntlAPI.methods ""
  | ["Intl",x], k =>
    if k = "name" ∨ k = "length" then IntlAPI.constructors ++ IntlAPI.methods ""
    else IntlAPI.methods x
  | "Intl" :: x :: _ :: _, _ => IntlAPI.methods x
  | _,_ => []

def table (s : Statement) := family s.target s.property

theorem stable {a b : Statement} (receiver : a.target = b.target)
    (key : a.property = b.property) :
    Properties.lookup (table a) a = Properties.lookup (table b) b := by
  unfold table
  rw [receiver,key]
  exact lookup_path_only _ receiver key

def parse := TemporalMetadata.parseWith "Intl"
def check := TemporalMetadata.checkFor table
def Verified := TemporalMetadata.VerifiedFor table

theorem verified {p} (ok : check p = true) : Verified p :=
  TemporalMetadata.verifiedFor table ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.IntlProperty
