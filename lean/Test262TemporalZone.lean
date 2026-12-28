import Test262TemporalZoneEffect

/-!
Carry the world across every source block. The for-of step re-reads
length on each pull. forEach captures a single initial bound. In both
forms, array literals and property reads use the actual current heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open Objects.Temporal.ZoneString (Zone Verdict label stamp Clock)
open GeneratorMeta (V str flag key)
open Values (Text)
open TemporalInvalid (text)

variable {S : Type} {r : Realm} {e : Aux} {k : Now.Kind} {w t : World S}
  {b : Block} {p : Program} {s : Bool}

def Execute (s : Bool) (time : Clock) (r : Realm) (e : Aux)
    (b : Block) (w t : World S) : Prop :=
  let step := Step s time r e b.kind b.action (S := S)
  match b.form with
  | .standalone => TemporalInfinity.Sequence step b.xs w t
  | .each => TemporalInfinity.ForEach e text step b.xs w t
  | .forOf =>
    ∃ a u, TemporalOffset.ArrayLiteral e w b.xs a u ∧
      TemporalOffset.Walk step a b.xs.length u 0 b.xs t

theorem each_valid {α : Type} {xs : List α} {x : α} {f : α → Bool}
    (ok : xs.all f = true) (mem : x ∈ xs) : f x = true := by
  induction mem with
  | head => rw [List.all_cons,Bool.and_eq_true] at ok; exact ok.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at ok; exact ih ok.2

theorem execute (s : Bool) (time : Clock) (live : Live r e k w) (ok : b.check k = true) :
    ∃ t, Execute s time r e b w t ∧ w.extendsHeap t := by
  rw [Block.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,_,len⟩,all⟩ := ok
  have run := fun x (m : x ∈ b.xs) (u : World S) (ext : w.extendsHeap u) =>
    effect s time (live.later ext) (each_valid all m)
  unfold Execute
  dsimp only
  cases b.form with
  | standalone => exact TemporalInfinity.sequenceAt run 0
  | each => exact TemporalInfinity.loop e true text run len
  | forOf =>
    obtain ⟨a,u,literal,ready,pres⟩ := TemporalOffset.literal e w len
    obtain ⟨t,loop,kept⟩ := TemporalOffset.walk (Step s time r e b.kind b.action) _ ready
      (fun _ _ ext => effect s time (live.later (World.append pres ext))) all
    exact ⟨t,⟨a,u,literal,loop⟩,World.append pres kept⟩

def Verified (s : Bool) : Program → Prop
  | [] => False
  | b::bs => b.kind ≠ .instant ∧
    ∀ (S : Type) (r : Realm) (e : Aux) (w : World S), Live r e b.kind w →
    ∀ clock : Clock, ∃ t, TemporalInfinity.Sequence (Execute s clock r e) (b::bs) w t ∧ w.extendsHeap t

theorem verified (ok : check p = true) (s : Bool) : Verified s p := by
  cases p with
  | nil => cases ok
  | cons b bs =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1,?_⟩
    intro S r e w live clock
    exact TemporalInfinity.sequenceAt
      (fun _ m _ ext => execute s clock (live.later ext) (each_valid ok.2 m)) 0

theorem realized {bs} (ok : Verified s (b::bs)) (time : Clock) :
    ∃ t, TemporalInfinity.Sequence (Execute s time TemporalNow.Fixture.realm Fixture.extra)
      (b::bs) (Fixture.init b.kind) t ∧ (Fixture.init b.kind).extendsHeap t :=
  ok.2 _ _ _ _ (Fixture.live _) time

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalZone
