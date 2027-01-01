import FlowTypedSearchScript
import Test262TypedSearchDetach

/-!
Both profiles retain strict source parsing and the host detach setting.
The decision procedure is sufficient for a proof. Bidirectional
equivalence is with the semantic PassWith predicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}
open TypedArrays (Element Witness)
open TypedArrayFamily (Features Family Factory Visits)
open DataViews (Bytes)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {f : Factory} {le : Bool} {family : Family} {data : Data}
  {mem : Bytes} {site : Site} {sites : List Site} {pr : TypedSearch.Program} {strict : Bool}


def PassWith (host strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File host p

def Pass := PassWith false

theorem passWith_iff {effective : String} :
    PassWith host strict effective ↔ TypedSearch.PassWith host strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedSearch.Pass strict effective := passWith_iff

theorem detach_iff {effective : String} :
    PassWith true strict effective ↔ TypedSearchDetach.Pass strict effective := passWith_iff

theorem both {withDetach : Bool} {src header body : String} {ts : Tokens} {p : TypedSearch.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withDetach p = true) (mode : Bool) :
    PassWith withDetach mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,validated checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : TypedSearch.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode

theorem detachBoth {src header body : String} {ts : Tokens} {p : TypedSearch.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : TypedSearchDetach.verify p = true) (mode : Bool) :
    PassWith true mode (script mode src) :=
  both bind comment lex read checked mode

end JsProof.Test262.TypedSearchComposition
