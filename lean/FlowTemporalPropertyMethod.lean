import FlowTemporalPropertyTables
import Test262MethodMetadata

/-!
The method profile accepts global "this" in Script mode. Normalization
changes only the lookup path and retains the same property key. The
optional first read and the helper still use the original holder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.MethodMetadataComposition
open Values Objects Properties
open TemporalPropertyComposition (FileFor valid)
open MethodMetadata (canonical atRoot)
variable {p : MethodMetadata.Program} {table : Table} {strict : Bool}

def File (table : Table) (p : MethodMetadata.Program) : Prop :=
  FileFor (fun _ => table) (canonical p)

theorem check_iff : MethodMetadata.check table p = true ↔ File table p :=
  TemporalPropertyComposition.checkFor_iff

theorem file_iff (good : valid table = true) :
    File table p ↔ MethodMetadata.Verified strict table p :=
  ⟨fun ran => MethodMetadata.verified (check_iff.mpr ran) strict,
   fun ok => (TemporalPropertyComposition.verifiedFor_iff good).mpr ok.reads⟩

theorem global_read {site : Site} (ran : File table p)
    (hit : Properties.lookup table (atRoot p.descriptor) = some site)
    (strict : Bool) : MethodMetadata.GlobalRead strict p.descriptor site := by
  obtain ⟨_,found,reads,_⟩ := (MethodMetadata.verified (check_iff.mpr ran) strict).helper
  cases Option.some.inj (hit.symm.trans found)
  exact reads

theorem complete {S : Type} {call : Calls S} {h t : Heap S} {o : Object}
    {i fn : ObjectId} {site : Site} (ran : File table p)
    (hit : Properties.lookup table (atRoot p.descriptor) = some site)
    (node : h.node i = some o)
    (own : o.own p.descriptor.key = some (site.descriptor fn)) :
    TemporalPropertyComposition.Trace call table h (atRoot p.descriptor) i p.initial
      [⟨atRoot p.descriptor,i,fn⟩] t ↔ t = h.setNode i (o.erase p.descriptor.key) := by
  rw [← MethodMetadata.property p.descriptor] at own ⊢
  exact TemporalPropertyComposition.complete (p := canonical p) (tables := fun _ => table)
    ran hit node own

def Pass (table : Table) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ MethodMetadata.parse ts = some p ∧ File table p

theorem pass_iff {effective : String} (good : valid table = true) :
    Pass table strict effective ↔ MethodMetadata.Pass table strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff good

theorem pass {src header body : String} {ts : MethodMetadata.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : MethodMetadata.lexAll body = .ok ts) (parsed : MethodMetadata.parse ts = some p)
    (ok : MethodMetadata.check table p = true) (strict : Bool) :
    Pass table strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.MethodMetadataComposition
