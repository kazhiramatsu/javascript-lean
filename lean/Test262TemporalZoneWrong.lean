import Test262TemporalZoneWrongSyntax

/-!
The second table is evaluated in the post-state of the first. This
includes every exception object created by the primitive tests. Both
modes quantify over the same preconditions and have an explicit model.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

def Executed (s : Bool) (r : Realm) (e : Aux) (te : TypeErrorInfo) (p : Program)
    {S : Type} (w t : World S) :=
  ∃ u, Loop s r e te p.kind true p.primitive w u ∧
    Loop s r e te p.kind false p.other u t ∧ w.extendsHeap t

def Verified (s : Bool) (p : Program) :=
  p.kind ≠ Now.Kind.instant ∧
  ∀ (S : Type) (r : Realm) (e : Aux) (te : TypeErrorInfo) (w : World S), Live r e te p.kind w →
    ∃ t, Executed s r e te p w t

variable {p : Program} {s : Bool}

theorem verified (ok : check p = true) (s : Bool) : Verified s p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_⟩
  intro S r e te w live
  obtain ⟨u,first,wu⟩ := loop s live ok.1.2
  obtain ⟨t,second,ut⟩ := loop s (live.later wu) ok.2
  exact ⟨_,_,first,second,World.append wu ut⟩

theorem realized (h : Verified s p) :
    ∃ t, Executed s TemporalNow.Fixture.realm Fixture.aux Fixture.info p (Fixture.world p.kind) t :=
  h.2 _ _ _ _ _ (Fixture.live _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalZoneWrong
