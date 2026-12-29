import Test262AggregateTargetDirect

/-!
Thread an arbitrary dense sequence of preset trap responses through one surviving constructor and fresh proxies. Each assertion is tied to its actual read. Derive a growth bound independent of response value, and prove the Symbol-inclusive fallback list and direct/custom cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)

inductive Loop : Store → List V → Store → Prop where
  | done : Loop h [] h
  | next : Constructed h none v →
    Lineage.direct (post h v) (newId h) = some (.normal (.object p),post h v) →
    Loop (post h v) vs t → Loop h (v::vs) t

theorem loop_iff {h : Store} (w : World h none) (vs : List V) :
    vs.all (fun v => decide (choose v = p)) = true ↔
      ∃ t, Loop h vs t ∧ World t none := by
  induction vs generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.done,w⟩,fun _ => rfl⟩
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨head,tail⟩
      have made := construct w v
      obtain ⟨t,iter,later⟩ := (ih made.world).mp tail
      have actual := made.result.prototype
      rw [head] at actual
      exact ⟨t,.next made actual iter,later⟩
    · rintro ⟨t,run,later⟩
      cases run with
      | next made eq iter =>
        have actual := Option.some.inj (made.result.prototype.symm.trans eq)
        exact ⟨Objects.Value.object.inj (Objects.Completion.normal.inj (Prod.mk.inj actual).1),
          (ih made.world).mpr ⟨t,iter,later⟩⟩

theorem Loop.progress {h t : Store} (run : Loop h vs t) :
    Extension h t ∧ h.nodes.length + vs.length ≤ t.nodes.length := by
  induction run with
  | done => exact ⟨.refl _,Nat.le_refl _⟩
  | @next h v tail t made _ _ ih =>
    have bound : h.nodes.length < (post h v).nodes.length :=
      Nat.lt_of_le_of_lt made.setup.extension.size (Heap.node_lt made.result.node)
    have n := Nat.add_le_add_right bound tail.length
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ⟨made.kept.trans ih.1,Nat.le_trans n ih.2⟩

def values (n : Nat) (s : Text) : List V :=
  [.undef,.primitive .null,number n,.primitive (.flag false),.primitive (.flag true),
   .symbol 99,text s,.object p]

theorem fallback (n : Nat) (s : Text) :
    ∃ t, Loop (start none) (values n s) t ∧ World t none :=
  (loop_iff (first none) _).mp rfl

def Custom (n expected : Nat) :=
  let h := start (some n)
  let v := Objects.Value.object custom
  let t := post h v
  Constructed h (some n) v ∧ Lineage.direct t (newId h) = some (.normal v,t) ∧
    Get noGetters t (newId h) (varKey "x") (.object (newId h)) 2 (.normal (number expected),t)

theorem custom_iff : number n = number expected ↔ Custom n expected := by
  constructor
  · intro eq
    have ready := construct (first (some n)) (.object custom)
    have got := inherited ready
    dsimp only at got
    rw [eq] at got
    exact ⟨ready,ready.result.prototype,got⟩
  · rintro ⟨made,_,read⟩
    have actual := Option.some.inj ((get_iff.mp (inherited made)).symm.trans (get_iff.mp read))
    exact Objects.Completion.normal.inj (Prod.mk.inj actual).1

inductive Program where
  | call (s : Text)
  | standard
  | customValue (n expected : Nat)
  | fallback (n : Nat) (s : Text)
  deriving Repr, Lean.ToExpr

def Program.dynamic : Program → Bool
  | .fallback _ _ => true
  | _ => false

def approved (dynamic : Bool) (prog : Program) :=
  decide (prog.dynamic = dynamic) &&
    match prog with
    | .call s => Strings.allowed s
    | .customValue n expected => decide (number n = number expected)
    | _ => true

def Observed (dynamic : Bool) (prog : Program) :=
  prog.dynamic = dynamic ∧
    match prog with
    | .call s => Strings.allowed s = true ∧ Direct seed none (.text s)
    | .standard => Direct seed (some ctor) .absent
    | .customValue n expected => Custom n expected
    | .fallback n s => ∃ t, Loop (start none) (values n s) t ∧ World t none

theorem approved_iff : approved dynamic prog = true ↔ Observed dynamic prog := by
  unfold approved Observed
  rw [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases prog with
  | standard => exact ⟨fun _ => direct ErrorIdentity.ready rfl _ rfl,fun _ => rfl⟩
  | call s =>
    exact ⟨fun ok => ⟨ok,direct ErrorIdentity.ready (m:=.text s) ok _ rfl⟩,fun ok => ok.1⟩
  | customValue n e => exact decide_eq_true_iff.trans custom_iff
  | fallback n s => exact ⟨fun _ => fallback n s,fun _ => rfl⟩

end JsProof.Test262.AggregateTarget
