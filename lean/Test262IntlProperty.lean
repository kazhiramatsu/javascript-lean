import Test262IntlAPI
import Test262TemporalProperty

/-!
Descriptors for Intl constructors, namespace functions and ordinary
methods. Optional typeof and SameValue assertions precede the
propertyHelper writes. Resolve the read and the destructive probe
independently. The input can read one method's length and check
another method's descriptor.
Only the receiver path and key select either signature.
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
def reference (s : Statement) (r : TemporalMetadata.Read) : Option Statement :=
  match r.path.reverse with
  | k::xs => some { s with target := xs.reverse, property := k }
  | _ => none

def observe (s : Statement) : Option TemporalMetadata.Read → Bool
  | none => true
  | some r =>
    (reference s r).any fun q =>
      (Properties.lookup (table q) q).any (fun site => TemporalMetadata.before q site (some r))

def Observed (s : Statement) : Option TemporalMetadata.Read → Prop
  | none => True
  | some r => ∃ q site, reference s r = some q ∧
      Properties.lookup (table q) q = some site ∧ site.entry ∈ table q ∧
      site.entry.locate q = some site.field ∧ TemporalMetadata.Observed q site (some r)

theorem observed {s : Statement} {r : Option TemporalMetadata.Read}
    (ok : observe s r = true) : Observed s r := by
  cases r with
  | none => trivial
  | some r =>
    rw [observe] at ok
    cases ref : reference s r with
    | none => rw [ref] at ok; cases ok
    | some q =>
      rw [ref] at ok
      cases found : Properties.lookup (table q) q with
      | none => simp only [Option.any,found] at ok; cases ok
      | some p =>
        simp only [Option.any,found] at ok
        have facts := lookup_site found
        exact ⟨q,p,ref,found,facts.1,facts.2,TemporalMetadata.observed ok⟩

def check (p : Program) :=
  observe p.descriptor p.initial && TemporalMetadata.checkFor table ⟨none,p.descriptor⟩

def Verified (p : Program) : Prop :=
  Observed p.descriptor p.initial ∧ TemporalMetadata.VerifiedFor table ⟨none,p.descriptor⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true] at ok
  exact ⟨observed ok.1,TemporalMetadata.verifiedFor table ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.IntlProperty
