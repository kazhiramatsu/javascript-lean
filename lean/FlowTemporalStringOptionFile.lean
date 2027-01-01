import FlowTemporalStringOptionCanonical

/-!
Arbitrary compatible realms as in Verified. The arithmetic evidence
is unchanged, and all heap effects are verified by the VM. The case
entry constructs the arithmetic output from the source via issue,
without a candidate heap. For check-accepted sources, canonical also
gives a candidate-free executable projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

def File (strict : Bool) (p : TemporalStringOption.Program) : Prop :=
  ∃ m u a arg out, Checked p m u a arg out ∧
    ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
      Global r e p.site w → Clear r w →
      ∃ z, TemporalWorld.Trace (compile strict r e p out) w (a,arg) z

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨m,u,a,arg,out,h,go⟩
    refine ⟨m,u,a,arg,out,h,?_⟩
    intro S r e w g clean
    obtain ⟨_,run⟩ := go S r e w g clean
    exact ⟨_,(execution_iff clean h).mp run⟩
  · rintro ⟨m,u,a,arg,out,h,go⟩
    refine ⟨m,u,a,arg,out,h,?_⟩
    intro S r e w g clean
    obtain ⟨_,run⟩ := go S r e w g clean
    exact ⟨_,(execution_iff clean h).mpr run⟩

theorem realized (h : File strict p) :
    ∃ r e m u a arg out, ∃ w t : World Unit, Global r e p.site w ∧ Clear r w ∧
      Checked p m u a arg out ∧ TemporalWorld.Trace (compile strict r e p out) w (a,arg) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,g,clean,ok,ran⟩ :=
    TemporalStringOption.realized (file_iff.mp h)
  exact ⟨_,_,_,_,_,_,_,_,_,g,clean,ok,(execution_iff clean ok).mpr ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalStringOption.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right' (and_congr_right' file_iff)

theorem pass {src header body : String} {ts : Tokens} {p : TemporalStringOption.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨out,m,u,a,arg,_,h⟩ := issued ok
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,m,u,a,arg,out,h,
    fun _ _ _ _ g clean => constructed strict g clean h⟩

end JsProof.Test262.TemporalStringOptionComposition
