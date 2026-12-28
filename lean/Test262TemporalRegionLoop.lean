import Test262TemporalRegionStep

/-!
Mixed inputs use the same array iteration and declaration rules as
the fixed-zone tests. A canonical named zone need not be the only
zone in a single forEach invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

def checkBlock (k : Now.Kind) (b : Block) :=
  decide (k = b.kind ∧ 0 < b.xs.length ∧ b.xs.length ≤ Arrays.maxLength) &&
    b.xs.all (test b.kind b.action)

def blocks : List Block → Bool
  | [] => false
  | b::bs => decide (b.kind ≠ Now.Kind.instant) && (b::bs).all (checkBlock b.kind)

def Execute {S : Type} (s : Bool) (h : Clock) (r : Realm) (e : Aux)
    (b : Block) (w t : World S) : Prop :=
  let step := Step s h r e b.kind b.action (S := S)
  match b.form with
  | .standalone => TemporalInfinity.Sequence step b.xs w t
  | .each => TemporalInfinity.ForEach e text step b.xs w t
  | .forOf =>
    ∃ a u, TemporalOffset.ArrayLiteral e w b.xs a u ∧
      TemporalOffset.Walk step a b.xs.length u 0 b.xs t

variable {S : Type} {w : World S} {r : Realm} {e : Aux} {k : Now.Kind}
  {b : Block} {bs : List Block} {s : Bool}

theorem execute (s : Bool) (h : Clock) (live : Live r e k w) (ok : checkBlock k b = true) :
    ∃ t, Execute s h r e b w t ∧ w.extendsHeap t := by
  rw [checkBlock,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,_,len⟩,all⟩ := ok
  have run := fun x (m : x ∈ b.xs) (u : World S) (ext : w.extendsHeap u) =>
    effect s h (live.later ext) (TemporalZone.each_valid all m)
  unfold Execute
  dsimp only
  cases b.form with
  | standalone => exact TemporalInfinity.sequenceAt run 0
  | each => exact TemporalInfinity.loop e true text run len
  | forOf =>
    obtain ⟨a,u,literal,ready,pres⟩ := TemporalOffset.literal e w len
    obtain ⟨t,loop,kept⟩ := TemporalOffset.walk (Step s h r e b.kind b.action) _ ready
      (fun _ _ ext => effect s h (live.later (World.append pres ext))) all
    exact ⟨t,⟨a,u,literal,loop⟩,World.append pres kept⟩

def Ran (s : Bool) : List Block → Prop
  | [] => False
  | b::bs => b.kind ≠ Now.Kind.instant ∧
    ∀ (S : Type) (r : Realm) (e : Aux) (w : World S), Live r e b.kind w →
    ∀ h : Clock, ∃ t, TemporalInfinity.Sequence (Execute s h r e) (b::bs) w t ∧ w.extendsHeap t

theorem ran (ok : blocks bs = true) (s : Bool) : Ran s bs := by
  cases bs with
  | nil => cases ok
  | cons b bs =>
    rw [blocks,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1,?_⟩
    intro S r e w live h
    exact TemporalInfinity.sequenceAt
      (fun _ m _ ext => execute s h (live.later ext) (TemporalZone.each_valid ok.2 m)) 0

theorem realized (ok : Ran s (b::bs)) (h : Clock) :
    ∃ t, TemporalInfinity.Sequence (Execute s h TemporalNow.Fixture.realm TemporalZone.Fixture.extra)
      (b::bs) (TemporalZone.Fixture.init b.kind) t ∧ (TemporalZone.Fixture.init b.kind).extendsHeap t :=
  ok.2 _ _ _ _ (TemporalZone.Fixture.live _) h

end JsProof.Test262.TemporalRegion
