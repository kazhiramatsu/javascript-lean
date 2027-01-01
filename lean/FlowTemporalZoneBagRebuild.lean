import FlowTemporalZoneBagCall

/-!
A legacy allocation determines source validity without fixing where
the next live world must allocate. Rebuild from the source data and
the new realm's actual constructor, preserving the newly chosen
identity through each later step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)
open TemporalInfinity (Series Sequence)
open TemporalZoneComposition (Loop)
variable {v : Option Point}
variable {w₀ u₀ t₀ : World T} {r₀ : Realm} {i₀ j₀ : ObjectId} {mode : Bool}


theorem prepared_check (given : Prepared mode r₀ w₀ b i₀ u₀) :
    b.all Point.check = true ∧ (b = none → i₀ = r₀.ctor) := by
  cases given with
  | absent => exact ⟨rfl,fun _ => rfl⟩
  | present _ _ ok _ made _ =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨made.created.1,decide_eq_true ok⟩,fun bad => nomatch bad⟩

theorem remake (live : State r k w) (old : Prepared mode r₀ w₀ b i₀ u₀) :
    ∃ i u, Prepared strict r w b i u ∧ Peer r u b i ∧ w.extendsHeap u :=
  TemporalZoneBag.prepare strict live (prepared_check old).1

theorem recopy (live : State r k w) (src : Peer r w b i)
    (old : Copy r₀ b i₀ enabled w₀ u₀) :
    ∃ u, Copy r b i enabled w u ∧ w.extendsHeap u := by
  unfold Copy at old ⊢
  cases enabled with
  | true =>
    obtain ⟨p,_,rfl,_,_,_,_⟩ := old
    obtain ⟨ready,slot,valid⟩ := src p rfl
    obtain ⟨j,t,alloc,keep⟩ := TemporalZoneBag.allocate live p.zone
      (n:=p.n) (Bool.and_eq_true_iff.mp valid).1
    have tag := ready.branded
    obtain ⟨_,_,_,_,node⟩ := ready
    have ne : i ≠ j := by
      intro same
      cases same
      rw [alloc.created.2.1] at node
      cases node
    exact ⟨t,⟨p,j,rfl,slot,tag,alloc,ne⟩,keep⟩
  | false =>
    exact ⟨_,rfl,World.unchanged _⟩

theorem reaccess {xs : Bag} {ks : List Part}
    (plain : Stored r xs j w) (clean : Clean r w)
    (old : Access w₀ j₀ xs ks .proceed) : Access w j xs ks .proceed := by
  induction ks with
  | nil => exact .done
  | cons key rest ih =>
    cases old with
    | more _ result tail => exact .more (plain.read clean key) result (ih tail)

theorem prior (plain : Stored r (d.bag x) j w) (clean : Clean r w)
    (old : Before w₀ j₀ d x) : Before w j d x :=
  ⟨plain.2,reaccess plain clean old.fields,plain.read clean .timeZone⟩

theorem reconvert (plain : Stored r (d.bag x) j w) (clean : Clean r w)
    (old : Convert w₀ j₀ d x choice) : Convert w j d x choice := by
  cases old with
  | rejected read bad => exact .rejected (prior plain clean read) bad
  | accepted read ok bounded year fields valid ns recover =>
    exact .accepted (prior plain clean read) ok bounded (reaccess plain clean year)
      fields valid ns recover

end JsProof.Test262.TemporalZoneBagComposition
