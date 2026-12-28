import Test262TemporalNowRun

/-!
The environment projects the standard UTC realm. The examples live,
ready and epoch make the assumptions and clock domains inhabited.
All readings in the specified domain are admitted, including ties.
No observation in this fragment requires an advancing system clock.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

def Opened {S : Type} (s : Bool) (r : Realm) (w : World S) (j : ObjectId) (name : String) :=
  (path name).Listed ∧ Resolved s w.heap r.root j (path name) ∧
  IntrinsicIntegrity.API.extensible.exec Integrity.ordinary w.heap (.object j) =
    some (.normal (flag true),w.heap)

def Verified (s : Bool) : Program → Prop
  | .extensible none =>
    Every .instant fun r w => Opened s r w r.zone "timeZoneId"
  | .extensible (some k) =>
    Every k fun r w => Opened s r w r.method k.name
  | .zoneType text =>
    Every .instant fun r w => ZoneRead s r w ∧ ∀ calls,
      IntrinsicType.typeOf calls Field.zone.result = .primitive (.text text)
  | .display text =>
    ∀ (S : Type) (h : Heap S) calls ids root i f,
      Display.Ready h calls ids root i f → Resolved s h root i .now ∧
      ∀ realm call, Conversion.Exotic.run (Display.ops calls f realm call) 1 h (some .string)
        (.object i) = some (.normal (.primitive (.text text)),h)
  | .proto k f =>
    Every k fun r w => ∀ x : Sample k, ∃ i t,
      Called s r k x [] w i t ∧
      Resolved s t.heap r.root (r.proto f) (.instanceProto f.name) ∧
      ∀ realm, Lineage.objectGet realm t.heap (.object i) =
        some (.normal (.object (r.proto f)),t.heap)
  | .distinct => Every .instant (Distinct s)
  | .once name k claims =>
    Every k fun r w => ∀ x : Sample k, ∃ i t,
      Called s r k x [] w i t ∧ TemporalBuiltin.Bound s name i ∧ Observed s r k t i false claims
  | .twice saved k l h => k ≠ .instant ∧ Every k (Two s saved k l h)

theorem verified {p : Program} (ok : check p = true) (s : Bool) : Verified s p := by
  cases p with
  | extensible method =>
    cases method with
    | none =>
      intro S r w live
      exact ⟨(listed .instant).2,(live.read s).2.1,
        live.enabledZone.executed .extensible⟩
    | some k =>
      intro S r w live
      exact ⟨(listed k).1,(live.read s).1,live.enabled.executed .extensible⟩
  | zoneType text =>
    intro S r w live
    have eq : str "string" = .primitive (.text text) := of_decide_eq_true ok
    exact ⟨⟨(live.read s).2.1,rfl⟩,fun calls => (sameZone calls).trans eq⟩
  | display text =>
    intro S h calls ids root i f ready
    have eq : TemporalBuiltin.Target.now.display = .primitive (.text text) := of_decide_eq_true ok
    refine ⟨TemporalBuiltin.resolved s ready.live.paths,?_⟩
    intro realm call
    rw [← eq]
    exact Display.string ready realm call
  | proto k f =>
    have eq : f = k.family := of_decide_eq_true ok
    subst f
    intro S r w live x
    obtain ⟨i,t,created⟩ := allocate w r.proto k x
    have run := called s live created [] (.inl rfl)
    exact ⟨i,t,run,(run.after.read s).2.2,fun realm => (created.query realm).1⟩
  | distinct => exact different s
  | once name k claims =>
    intro S r w live x
    obtain ⟨i,t,created⟩ := allocate w r.proto k x
    have run := called s live created [] (.inl rfl)
    exact ⟨i,t,run,TemporalBuiltin.bound s name i,observe s run.after created ok⟩
  | twice saved k l h =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨of_decide_eq_true ok.1.1,two s saved ok.1.2 ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩


end JsProof.Test262.TemporalNow
