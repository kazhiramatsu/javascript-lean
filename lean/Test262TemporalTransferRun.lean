import Test262TemporalTransferInvoke

/-!
The receiver survives abrupt and successful branches, array iteration
and each subsequent assignment. forEach captures length once. for-of
reads the current array length at each iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

def Step (s : Bool) (r : Realm) (e : Endpoints) (m : Method) (v : Option Payload)
    (i : ObjectId) (a : Action) (x : Text) (w t : World S) : Prop :=
  Receiver r m v i w ∧ r.calls (callable r m) = true ∧ (target m).Listed ∧
  TemporalBuiltin.Resolved s w.heap r.root (callable r m) (target m) ∧
  (m.constructor = false → ∀ call, Get call w.heap i (key m.name) (.object i) 2
    (.normal (.object r.fn),w.heap)) ∧
  ∃ u, Arguments r i x w m u ∧ Observation s r e m v x u t a

variable {S : Type} {w t u : World S} {r : Realm} {e : Endpoints} {m : Method}
  {s : Bool} {p : Program} {v : Option Payload} {i j : ObjectId} {x : Text}
variable {a : Action} {b : Block}

theorem effect (s : Bool) (live : Live r e m w) (src : Receiver r m v i w)
    (ok : test m v a x = true) : ∃ t, Step s r e m v i a x w t ∧ w.extendsHeap t := by
  obtain ⟨listed,resolve⟩ := live.resolved s
  obtain ⟨u,passed,wu⟩ := arguments x src live
  obtain ⟨t,result,ut⟩ := observe s (live.preserved wu) src.1 ok
  exact ⟨t,⟨src,live.callee,listed,resolve,src.method live,u,passed,result⟩,World.append wu ut⟩

def Execute (s : Bool) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (i : ObjectId) (b : Block) (w t : World S) : Prop :=
  let step := Step s r e m v i b.action (S := S)
  match b.form with
  | .standalone => TemporalInfinity.Sequence step b.xs w t
  | .each => TemporalInfinity.ForEach r text step b.xs w t
  | .forOf =>
    ∃ a u, TemporalOffset.ArrayLiteral r w b.xs a u ∧
      TemporalOffset.Walk step a b.xs.length u 0 b.xs t

theorem execute (s : Bool) (live : Live r e m w) (src : Receiver r m v i w) (ok : b.check m v = true) :
    ∃ t, Execute s r e m v i b w t ∧ w.extendsHeap t := by
  rw [Block.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,len⟩,all⟩ := ok
  have run := fun x (m : x ∈ b.xs) (u : World S) (ext : w.extendsHeap u) =>
    effect s (live.preserved ext) (src.later ext) (TemporalZone.each_valid all m)
  unfold Execute
  dsimp only
  cases b.form with
  | standalone => exact TemporalInfinity.sequenceAt run 0
  | each => exact TemporalInfinity.loop r true text run len
  | forOf =>
    obtain ⟨a,u,literal,ready,pres⟩ := TemporalOffset.literal r w len
    obtain ⟨t,loop,kept⟩ := TemporalOffset.walk (Step s r e m v i b.action) _ ready
      (fun _ _ ext => effect s (live.preserved (World.append pres ext)) (src.later (World.append pres ext))) all
    exact ⟨t,⟨a,u,literal,loop⟩,World.append pres kept⟩

def Executed (s : Bool) (r : Realm) (e : Endpoints) (p : Program) (w t : World S) :=
  ∃ v i u, Prepared s r p w v i u ∧
    TemporalInfinity.Sequence (Execute s r e p.method v i) p.rows u t ∧
    Receiver r p.method v i t ∧ w.extendsHeap t

def Verified (s : Bool) (p : Program) :=
  !p.rows.isEmpty = true ∧ ∀ {S : Type} {r : Realm} {e : Endpoints} {w : World S},
    Live r e p.method w → ∃ t, Executed s r e p w t

theorem verified (ok : check p = true) (s : Bool) : Verified s p := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨v,setup,all⟩ := some_hit ok.2
  refine ⟨ok.1,?_⟩
  intro S r e w live
  obtain ⟨i,u,made,src,wu⟩ := initializeSource s live setup
  obtain ⟨t,ran,ut⟩ := TemporalInfinity.sequenceAt
    (fun b mem x ext => execute s ((live.preserved wu).preserved ext) (src.later ext)
      (TemporalZone.each_valid all mem)) 0
  exact ⟨t,v,i,u,made,ran,src.later ut,World.append wu ut⟩

theorem realized (ok : Verified s p) : ∃ t,
    Executed s (Fixture.realm p.method) Fixture.endpoints p (Fixture.world p.method) t :=
  ok.2 (Fixture.live _)

end JsProof.Test262.TemporalTransfer
