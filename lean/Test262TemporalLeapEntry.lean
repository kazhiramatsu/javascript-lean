import Test262TemporalLeapStorage

/-!
Set up the receiver before reading the argument. A reversed compare converts
the other argument first. A UTC wrapper retains the value of plainTime,
which may itself be a fresh object rather than a primitive string.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

open TemporalInvalid (MemberLookup Enters Evaluate BeforeString enters)
open TemporalRecord (other)

def optionObject (r : Realm) : Object :=
  ({ prototype := some r.objectProto } : Object).put (key "overflow") (.fresh (GeneratorMeta.str "reject"))

inductive Direct (r : Realm) (w : World S) : Bool → World S → Prop where
  | ordinary : Direct r w false w
  | configured : t = w.push (optionObject r) none →
      IntrinsicOwn.Reads t.heap w.heap.nodes.length (key "overflow") (GeneratorMeta.str "reject") →
      Direct r w true t

inductive Entered (r : Realm) (s : Site) (b : Option Fixture) (w : World S)
    (i : ObjectId) (arg : V) (reject : Bool) : Attempt → World S → Prop where
  | direct : s.op = .fromString → Direct r w reject t → Entered r s b w i arg reject .direct t
  | compare {first x k u z} : s.op = .compare → Evaluate r w i x k u →
      Ready r u s.family k → u.internal k = other b x → BeforeString r u k first z →
      Entered r s b w i arg reject (.compare first x) z
  | member : MemberLookup r s w i → w.internal i = other b .bound →
      Enters s w i [arg] → Entered r s b w i arg reject .receiver w
  | wrap : s.op = .toZonedDateTime → s.family = .date → MemberLookup r s w i →
      w.internal i = other b .bound → t = w.push (zoned r arg) none →
      Enters s t i [.object w.heap.nodes.length] → Wrapped t w.heap.nodes.length arg →
      Entered r s b w i arg reject .plainTimeBag t

variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j : ObjectId} {src : Source} {arg : V} {x : Step} {strict : Bool}

theorem direct (r : Realm) (w : World S) (reject : Bool) :
    ∃ t, Direct r w reject t ∧ w.extendsHeap t := by
  cases reject
  · exact ⟨_,.ordinary,World.unchanged _⟩
  · obtain ⟨_,node,_,ext⟩ := World.push_state w (optionObject r) none
    exact ⟨_,.configured rfl (IntrinsicOwn.reads (w := true) (e := true) (c := true)
      node (Object.own_put _ _ _)),ext⟩

theorem enter_arguments (arg : V) (live : Live r s w) (ctx : Bound r w s b i)
    (ok : x.call.admitted s b = true) (opt : useReject s x = true) :
    ∃ t, Entered r s b w i arg x.reject x.call t ∧ w.extendsHeap t := by
  generalize h : x.call = a at ok ⊢
  cases a with
  | direct =>
    obtain ⟨_,run,more⟩ := direct r w x.reject
    exact ⟨_,.direct (of_decide_eq_true ok) run,more⟩
  | offset _ =>
    have bad := opt
    rw [useReject,h] at bad
    cases bad
  | compare first item =>
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,made,ready,wu⟩ := TemporalInvalid.evaluate ctx.ready ok.2
    obtain ⟨_,step,uz⟩ := TemporalInvalid.before first ready
    exact ⟨_,.compare ok.1 made ready (TemporalRecord.evaluated ctx ok.2 made) step,World.append wu uz⟩
  | receiver =>
    simp only [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := ctx.ready ok.2
    exact ⟨_,.member (ready.method live ok.1.1) (TemporalRecord.slot ctx ok.2)
      (enters ready _),World.unchanged _⟩
  | plainTimeBag =>
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := ctx.ready ok.2
    have member : s.op.proto = true := by rw [ok.1.1]; rfl
    have ext := World.push_preserves w (zoned r arg) none
    exact ⟨_,.wrap ok.1.1 ok.1.2 (ready.method live member) (TemporalRecord.slot ctx ok.2)
      rfl (enters (ready.preserved ext) _) (wrapped _ _ _),ext⟩

theorem enter (arg : V) (live : Live r s w) (ctx : Bound r w s b i)
    (check : Checked s b src x) :
    ∃ t, Entered r s b w i arg x.reject x.call t ∧ w.extendsHeap t :=
  enter_arguments arg live ctx check.admitted check.option

end JsProof.Test262.TemporalLeap
