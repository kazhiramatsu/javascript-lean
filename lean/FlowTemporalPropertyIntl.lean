import FlowTemporalPropertyIntlHeap

/-!
Complete Intl property scripts. The optional read can refer to a
different entry. Its path is resolved before the destructive helper
and both actions execute on the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPropertyComposition
open Values Objects Properties
open TemporalPropertyComposition (Trace valid valid_branch)
open IntlProperty (table)
variable {s q : Statement} {p : IntlProperty.Program} {strict : Bool}
  {r : TemporalMetadata.Read} {first site : Site}

def File (p : IntlProperty.Program) : Prop :=
  match p.initial with
  | none => PropertyComposition.Universal (table p.descriptor) p.descriptor
  | some r => ∃ q first site, IntlProperty.reference p.descriptor r = some q ∧
      Properties.lookup (table q) q = some first ∧
      Properties.lookup (table p.descriptor) p.descriptor = some site ∧
      Joint p.descriptor q r first site

theorem file_iff : File p ↔ IntlProperty.Verified p := by
  unfold File IntlProperty.Verified
  rw [← descriptor_iff]
  cases init : p.initial with
  | none => exact ⟨fun proof => ⟨trivial,proof⟩,And.right⟩
  | some r =>
    constructor
    · rintro ⟨q,first,site,ref,read,hit,ok⟩
      obtain ⟨member,located⟩ := lookup_site read
      obtain ⟨seen,proof⟩ := (joint_iff hit).mp ok
      exact ⟨⟨q,first,ref,read,member,located,seen⟩,proof⟩
    · rintro ⟨⟨q,first,ref,read,_,_,seen⟩,site,hit,all⟩
      exact ⟨q,first,site,ref,read,hit,
        (joint_iff hit).mpr ⟨seen,site,hit,all⟩⟩

theorem check_iff : IntlProperty.check p = true ↔ File p :=
  verified_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ IntlProperty.parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ IntlProperty.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : IntlProperty.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : IntlProperty.lexAll body = .ok ts) (parsed : IntlProperty.parse ts = some p)
    (ok : IntlProperty.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.IntlPropertyComposition
