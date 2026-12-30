import Test262TemporalZoneBagInvoke

/-!
A forEach callback can construct a new peer for each element. Outer
peers remain shared across the entire list of assertions. An abrupt
conversion caught by assert.throws resumes in the extended heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point} {g : Block} {q : Group} {p : Program}

def Enter (s : Bool) (r : Realm) (b : Option Point) (i : ObjectId) (g : Block)
    (v : Option Point) (j : ObjectId) (w t : World S) :=
  if g.dynamic then Prepared s r w v j t else v = b ∧ j = i ∧ w = t

def Step (s : Bool) (r : Realm) (k : Kind) (b : Option Point) (i : ObjectId)
    (g : Block) (x : Text) (w t : World S) :=
  ∃ v j u, runPeer k b g.dynamic x = some v ∧ Enter s r b i g v j w u ∧
    TemporalInfinity.Sequence (Call s r k v j x) g.items u t

theorem step (s : Bool) (h : State r k w) (peer : Peer r w b i)
    (ok : visit k b g x = true) : ∃ t, Step s r k b i g x w t ∧ w.extendsHeap t := by
  obtain ⟨v,hit,c⟩ := TemporalTransfer.some_hit ok
  obtain ⟨good,all⟩ := Bool.and_eq_true_iff.mp c
  have start : ∃ j u, Enter s r b i g v j w u ∧ Peer r u v j ∧ w.extendsHeap u := by
    unfold Enter
    cases dyn : g.dynamic with
    | false =>
      rw [dyn] at hit
      change some b = some v at hit
      cases hit
      exact ⟨_,_,⟨rfl,rfl,rfl⟩,peer,World.unchanged _⟩
    | true =>
      have valid : v.all Point.check = true := by
        cases v with
        | none => rfl
        | some p => exact (Bool.and_eq_true_iff.mp good).2
      exact prepare s h valid
  obtain ⟨j,u,built,present,wu⟩ := start
  obtain ⟨t,steps,ut⟩ := TemporalInfinity.sequenceAt
    (fun a mem _ ext => call s ((h.later wu).later ext) (present.later ext)
      good (TemporalZone.each_valid all mem)) 0
  exact ⟨t,⟨v,j,u,hit,built,steps⟩,World.append wu ut⟩

def Execute (s : Bool) (r : Realm) (k : Kind) (b : Option Point) (i : ObjectId)
    (g : Block) (w t : World S) :=
  let run := Step s r k b i g (S := S)
  match g.form with
  | .standalone => TemporalInfinity.Sequence run g.xs w t
  | .each => TemporalInfinity.ForEach r text run g.xs w t
  | .forOf => ∃ a u, TemporalOffset.ArrayLiteral r w g.xs a u ∧
      TemporalOffset.Walk run a g.xs.length u 0 g.xs t

theorem execute (s : Bool) (h : State r k w) (peer : Peer r w b i)
    (ok : g.check k b = true) : ∃ t, Execute s r k b i g w t ∧ w.extendsHeap t := by
  rw [Block.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,len⟩,_⟩,all⟩ := ok
  have run := fun x (m : x ∈ g.xs) (u : World S) (ext : w.extendsHeap u) =>
    step s (h.later ext) (peer.later ext) (TemporalZone.each_valid all m)
  unfold Execute
  dsimp only
  cases g.form with
  | standalone => exact TemporalInfinity.sequenceAt run 0
  | each => exact TemporalInfinity.loop r true text run len
  | forOf =>
    obtain ⟨a,u,literal,initial,pres⟩ := TemporalOffset.literal r w len
    obtain ⟨t,loop,kept⟩ := TemporalOffset.walk (Step s r k b i g) _ initial
      (fun _ _ ext => step s (h.later (World.append pres ext)) (peer.later (World.append pres ext))) all
    exact ⟨t,⟨a,u,literal,loop⟩,World.append pres kept⟩

def Run (s : Bool) (r : Realm) (k : Kind) (q : Group) (w t : World S) :=
  ∃ i u, Prepared s r w q.peer i u ∧
    TemporalInfinity.Sequence (Execute s r k q.peer i) q.blocks u t ∧ Peer r t q.peer i

theorem run (s : Bool) (h : State r k w) (ok : q.check k = true) :
    ∃ t, Run s r k q w t ∧ w.extendsHeap t := by
  rw [Group.check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨i,u,made,peer,wu⟩ := prepare s h ok.1.1
  obtain ⟨t,ran,ut⟩ := TemporalInfinity.sequenceAt
    (fun g mem _ ext => execute s ((h.later wu).later ext) (peer.later ext)
      (TemporalZone.each_valid ok.2 mem)) 0
  exact ⟨_,⟨i,u,made,ran,peer.later ut⟩,World.append wu ut⟩

def Executed (s : Bool) (r : Realm) (p : Program) (w t : World S) :=
  TemporalInfinity.Sequence (Run s r p.kind) p.groups w t ∧ w.extendsHeap t

def Verified (s : Bool) (p : Program) :=
  !p.groups.isEmpty = true ∧ ∀ {S : Type} {r : Realm} {w : World S},
    State r p.kind w → ∃ t, Executed s r p w t

theorem verified (ok : check p = true) (s : Bool) : Verified s p := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro S r w h
  exact TemporalInfinity.sequenceAt
    (fun q mem _ ext => run s (h.later ext) (TemporalZone.each_valid ok.2 mem)) 0

theorem realized (ok : Verified s p) : ∃ t, Executed s realm p (world p.kind) t :=
  ok.2 (live _)

end JsProof.Test262.TemporalZoneBag
