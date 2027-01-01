import FlowTemporalZoneStep

/-!
File consumes the original binding, token and syntax witnesses. The
script uses any live heap, auxiliary clock and initial label table,
and returns the exact final world. The previous Verified predicate
only observes that world. Projecting the final label table yields
exactly its step relations, and labels for every prior allocation
remain unchanged even across several independent loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}
open Objects.Temporal.ZoneString (Clock stamp)
open TemporalZone (Realm Block Program store)
variable {time : Clock} {kind : Now.Kind} {env : Realm} {a : Action} {block : Block}
  {p : TemporalZone.Program} {sample : ISO.Bounds.Stamp}


def File (strict : Bool) : TemporalZone.Program → Prop
  | [] => False
  | b::bs => b.kind ≠ .instant ∧
    ∀ (S : Type) (env : Realm) (r : TemporalInvalid.Realm) (w : World S),
    TemporalZone.Live env r b.kind w →
    ∀ (time : Clock) (global : Object) (zs : Zones), ∃ t zt,
      Trace (scriptCode strict global time env r (b::bs)) w zs () t zt ∧ Preserved w zs t zt

theorem file_iff : File strict p ↔ TemporalZone.Verified strict p := by
  cases p with
  | nil => exact Iff.rfl
  | cons b bs =>
    constructor
    · rintro ⟨first,all⟩
      refine ⟨first,?_⟩
      intro S env r w live time
      obtain ⟨t,zt,ran,keep⟩ := all S env r w live time {} (fun _ => none)
      exact ⟨t,(script_iff.sound ran).1,keep.heap⟩
    · rintro ⟨first,all⟩
      refine ⟨first,?_⟩
      intro S env r w live time global zs
      obtain ⟨t,steps,_⟩ := all S env r w live time
      obtain ⟨zt,run⟩ := (script_iff (global:=global)).complete (zs:=zs) steps
      exact ⟨t,zt,run,(script_iff.sound run).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith TemporalZone.lexAll strict effective ts ∧
    TemporalZone.parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalZone.Pass strict effective :=
  ⟨fun ⟨ts,p,lex,read,run⟩ => ⟨ts,p,lex,read,file_iff.mp run⟩,
   fun ⟨ts,p,lex,read,run⟩ => ⟨ts,p,lex,read,file_iff.mpr run⟩⟩

theorem pass {src header body : String} {ts : TemporalZone.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalZone.lexAll body = .ok ts) (parsed : TemporalZone.parse ts = some p)
    (ok : TemporalZone.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (TemporalZone.verified ok strict)⟩

end JsProof.Test262.TemporalZoneComposition
