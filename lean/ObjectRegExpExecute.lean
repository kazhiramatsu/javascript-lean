import ObjectRegExpCaptureArray

/-! RegExpBuiltinExec on an initialized non-Unicode matcher. Use the
same operations as RegExpUnit. All lastIndex reads, coercions and strict
writes are observable. An unsupported case fold or array bound never
produces an ECMAScript completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text)
open Outcome (after Follows)
open RegExpExec (lastKey)
open RegExpUnit (Ops)

def supported (p : Code) (s : Text) : Bool :=
  decide (s.length ≤ ArraySearch.limit ∧ p.captures < Arrays.maxLength) &&
    (!p.fold || s.all fun u => u < 128)

variable {S : Type}

def write (ops : Ops S) (i : ObjectId) (n : Nat) (h : Heap S) :=
  set ops.setter h i lastKey (.primitive (.number (.ofNat n))) (.object i) ops.fuel

def Written (ops : Ops S) (i : ObjectId) (n : Nat) (h : Heap S) :=
  Set ops.setter h i lastKey (.primitive (.number (.ofNat n))) (.object i) ops.fuel

def commit (ops : Ops S) (p : Code) (s : Text) (i : ObjectId) (r : Result) (h : Heap S) :=
  if p.stateful then
    after (write ops i (last r) h) fun ok t =>
      some (if ok then materialize ops.arrayPrototype s p.captures r t else (.typeError,t))
  else some (materialize ops.arrayPrototype s p.captures r h)

def Committed (ops : Ops S) (p : Code) (s : Text) (i : ObjectId) (r : Result) (h : Heap S)
    (out : Outcome S AnswerId) :=
  if p.stateful then
    Follows (Written ops i (last r) h) (fun ok t result =>
      if ok then Materialized ops.arrayPrototype s p.captures t r result
      else (Completion.typeError,t) = result) out
  else Materialized ops.arrayPrototype s p.captures h r out

def run (ops : Ops S) (p : Code) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u => commit ops p s i (p.seek s n) u
  else none

def Executed (ops : Ops S) (p : Code) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  supported p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        fun n u result => ∃ r, p.Selected s n r ∧ Committed ops p s i r u result) out

variable {ops : Ops S} {p : Code} {s : Text} {h t : Heap S} {i : ObjectId}

theorem commit_iff (small : p.captures < Arrays.maxLength) :
    commit ops p s i r h = some out ↔ Committed ops p s i r h out := by
  rw [commit,Committed]
  split
  · apply Outcome.after_iff (fun _ => set_iff.symm)
    intro ok t
    cases ok with
    | false => exact ⟨Option.some.inj,congrArg some⟩
    | true => exact ⟨fun eq => (materialize_iff small).mp (Option.some.inj eq),
        fun hit => congrArg some ((materialize_iff small).mpr hit)⟩
  · exact ⟨fun eq => (materialize_iff small).mp (Option.some.inj eq),
      fun hit => congrArg some ((materialize_iff small).mpr hit)⟩

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
    rw [and_iff_right ok]
    refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun n u => ?_
    constructor
    · exact fun eq => ⟨_,seek_iff.mp rfl,(commit_iff small).mp eq⟩
    · rintro ⟨r,selected,finish⟩
      rw [seek_iff.mpr selected]
      exact (commit_iff small).mpr finish
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem reset (state : p.stateful = true) (set : Written ops i 0 h (.normal true,t)) (s : Text) :
    Committed ops p s i none h (.normal none,t) := by
  rw [Committed,ite_eq_left state]
  exact .normal set Materialized.absent

theorem readonly (state : p.stateful = true)
    (set : Written ops i (last r) h (.normal false,t)) (s : Text) :
    Committed ops p s i r h (.typeError,t) := by
  rw [Committed,ite_eq_left state]
  exact .normal set rfl

theorem disabled (off : p.stateful = false) (v : Values.Number) :
    p.start v = 0 ∧ (Committed ops p s i r h out ↔
      Materialized ops.arrayPrototype s p.captures h r out) := by
  rw [Code.start,Committed,off];exact ⟨rfl,Iff.rfl⟩

end JsProof.Objects.RegExpCore
