import Test262TemporalInvalidOperand

/-!
Separate call setup from the string conversion. A missing internal slot
would produce TypeError, and an invalid other argument could raise an
unrelated RangeError. Both must be ruled out before reaching the parse.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal Values
open GeneratorMeta (V key ascii str)
open IntrinsicOwn (Reads)

variable {S : Type} {w t : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i : ObjectId} {arg : Text}

def MemberLookup (r : Realm) (s : Site) (w : World S) (i : ObjectId) : Prop :=
  ∀ call, Get call w.heap i (key s.op.name) (.object i) 2 (.normal (.object r.fn),w.heap)

def Enters (s : Site) (w : World S) (i : ObjectId) (args : List V) : Prop :=
  ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require s.family) (.object i) args w.heap k = k i args w.heap

theorem enters (ready : Ready r w s.family i) (args : List V) : Enters s w i args :=
  fun _ k => accepted ready.branded args w.heap k

def options (r : Realm) (m : Text) : Object :=
  TemporalBrand.record r.toRealm "offset" (.text m) none

def bag (r : Realm) (x : Text) : Object :=
  TemporalBrand.record r.toRealm "plainTime" (.text x) (some ("timeZone",.text (ascii "UTC")))

structure BagFields (w : World S) (j : ObjectId) (x : Text) : Prop where
  timeZone : Reads w.heap j (key "timeZone") (str "UTC")
  plainTime : Reads w.heap j (key "plainTime") (.primitive (.text x))

theorem fields (r : Realm) (w : World S) (x : Text) :
    BagFields (w.push (bag r x) none) w.heap.nodes.length x := by
  have node := (World.push_state w (bag r x) none).2.1
  constructor
  · exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node
      (Object.own_put _ _ _)
  · apply IntrinsicOwn.reads (w := true) (e := true) (c := true) node
    have ne : key "plainTime" ≠ key "timeZone" := by decide
    unfold bag TemporalBrand.record
    rw [Object.own_put_other _ ne,Object.own_put]
    rfl

inductive Invoked (r : Realm) (s : Site) (i : ObjectId) (x : Text) (w : World S) :
    Attempt → World S → Prop where
  | direct : s.op = .fromString → Invoked r s i x w .direct w
  | offset {m} : s.op = .fromString → s.family = .zonedDateTime → validOffset m = true →
      Invoked r s i x w (.offset m) (w.push (options r m) none)
  | compare {other first j a t} : s.op = .compare → Evaluate r w i other j a →
      Ready r a s.family j → BeforeString r a j first t →
      Invoked r s i x w (.compare first other) t
  | receiver : s.op.proto = true → s.op ≠ .toZonedDateTime → MemberLookup r s w i →
      Enters s w i [.primitive (.text x)] → Invoked r s i x w .receiver w
  | plainTimeBag {t : World S} : s.op = .toZonedDateTime → s.family = .date → MemberLookup r s w i →
      t = w.push (bag r x) none → Enters s t i [.object w.heap.nodes.length] →
      BagFields t w.heap.nodes.length x → Invoked r s i x w .plainTimeBag t

theorem invoked (x : Text) {a : Attempt} (live : Live r s w) (shared : Shared r w s b i)
    (ok : a.admitted s b = true) : ∃ t, Invoked r s i x w a t ∧ w.extendsHeap t := by
  cases a with
  | direct => exact ⟨_,.direct (of_decide_eq_true ok),World.unchanged _⟩
  | offset m =>
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨_,.offset ok.1.1 ok.1.2 ok.2,World.push_preserves _ _ _⟩
  | compare first other =>
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨j,u,run,ready,pres⟩ := evaluate shared ok.2
    obtain ⟨t,step,kept⟩ := before first ready
    exact ⟨t,.compare ok.1 run ready step,World.append pres kept⟩
  | receiver =>
    simp only [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := shared ok.2
    exact ⟨_,.receiver ok.1.1 ok.1.2 (ready.method live ok.1.1) (enters ready _),World.unchanged _⟩
  | plainTimeBag =>
    rw [Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := shared ok.2
    have member : s.op.proto = true := by rw [ok.1.1]; rfl
    have pres := World.push_preserves w (bag r x) none
    exact ⟨_,.plainTimeBag ok.1.1 ok.1.2 (ready.method live member) rfl
      (enters (ready.preserved pres) _) (fields _ _ _),pres⟩

end JsProof.Test262.TemporalInvalid
