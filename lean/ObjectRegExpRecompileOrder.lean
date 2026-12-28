import ObjectRegExpRecompile

/-! RequireInternalSlot comes first. A branded pattern bypasses
all property reads. Otherwise ToString(pattern) precedes ToString(flags),
and both precede validation. Each abrupt path retains its own state. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRecompile
open Values (Text)
variable {α S : Type} {r : Runtime α S} {m : Memory α S}

def input (r : Runtime α S) (m : Memory α S) : Value → Option (Converted α S)
  | .primitive .undef => some (.normal [],m)
  | .primitive (.text s) => some (.normal s,m)
  | .symbol _ => some (.typeError,m)
  | other => r.coerce m other

def after (first : Option (Converted α S))
    (next : Text → Memory α S → Option (Reply α S)) : Option (Reply α S) :=
  match first with
  | none => none
  | some (.normal s,t) => next s t
  | some (.throwValue v,t) => some (.raised v,t)
  | some (.typeError,t) => some (.typeError,t)

inductive Follows (first : Option (Converted α S))
    (step : Text → Memory α S → Reply α S → Prop) : Reply α S → Prop where
  | normal : first = some (.normal s,h) → step s h out → Follows first step out
  | raised : first = some (.throwValue v,h) → Follows first step (.raised v,h)
  | error : first = some (.typeError,h) → Follows first step (.typeError,h)

theorem follows_iff {first : Option (Converted α S)} {next step}
    (correct : ∀ s h out, next s h = some out ↔ step s h out) :
    after first next = some out ↔ Follows first step out := by
  constructor
  · cases first with
    | none => intro eq;cases eq
    | some w =>
      rcases w with ⟨c,t⟩
      cases c with
      | normal s => exact fun eq => .normal rfl ((correct s t _).mp eq)
      | throwValue => intro eq;cases eq;exact .raised rfl
      | typeError => intro eq;cases eq;exact .error rfl
  · intro run
    cases run with
    | normal hit ran => rw [hit];exact (correct _ _ _).mpr ran
    | raised hit => rw [hit];rfl
    | error hit => rw [hit];rfl

def parameters (r : Runtime α S) (m : Memory α S) (i : ObjectId)
    (pattern flags : Value) : Option (Reply α S) :=
  match m.read pattern with
  | some p => if flags = .undef then finish r m i p.source p.flags else some (.typeError,m)
  | none => after (input r m pattern) fun s h =>
      after (input r h flags) fun f t => finish r t i s f

inductive Parameters (r : Runtime α S) (m : Memory α S) (i : ObjectId)
    (pattern flags : Value) : Reply α S → Prop where
  | clone : m.read pattern = some p → flags = .undef → Finished r m i p.source p.flags out →
      Parameters r m i pattern flags out
  | denied : m.read pattern = some p → flags ≠ .undef →
      Parameters r m i pattern flags (.typeError,m)
  | convert : m.read pattern = none →
      Follows (input r m pattern) (fun s h =>
        Follows (input r h flags) (fun f t => Finished r t i s f)) out →
      Parameters r m i pattern flags out

theorem parameters_iff : parameters r m i p f = some out ↔ Parameters r m i p f out := by
  constructor
  · unfold parameters
    cases hit : m.read p with
    | none =>
      exact fun run => .convert hit ((follows_iff (fun _ _ _ =>
        follows_iff (fun _ _ _ => finished_iff))).mp run)
    | some pat =>
      dsimp only
      split
      next eq => exact fun run => .clone hit eq (finished_iff.mp run)
      next no => intro eq;cases eq;exact .denied hit no
  · intro run
    unfold parameters
    cases run with
    | clone hit eq good =>
      rw [hit];dsimp only;rw [ite_eq_left eq];exact finished_iff.mpr good
    | denied hit no => rw [hit];dsimp only;rw [ite_eq_right no]
    | convert hit ran =>
      rw [hit]
      exact (follows_iff (fun _ _ _ => follows_iff (fun _ _ _ => finished_iff))).mpr ran

def require (m : Memory α S) : Value → Option ObjectId
  | .object i => if (m.slots i).isSome then some i else none
  | _ => none

def compile (r : Runtime α S) (m : Memory α S) (receiver p f : Value) : Option (Reply α S) :=
  match require m receiver with
  | none => some (.typeError,m)
  | some i => parameters r m i p f

inductive Compiled (r : Runtime α S) (m : Memory α S) (receiver p f : Value) :
    Reply α S → Prop where
  | missing : require m receiver = none → Compiled r m receiver p f (.typeError,m)
  | branded : require m receiver = some i → Parameters r m i p f out →
      Compiled r m receiver p f out

theorem compiled_iff : compile r m x p f = some out ↔ Compiled r m x p f out := by
  constructor
  · unfold compile
    cases hit : require m x with
    | none => intro eq;cases eq;exact .missing hit
    | some => exact fun run => .branded hit (parameters_iff.mp run)
  · intro run
    unfold compile
    cases run with
    | missing bad => rw [bad]
    | branded hit good => rw [hit];exact parameters_iff.mpr good

theorem deterministic (a : Compiled r m x p f y) (b : Compiled r m x p f z) : y = z :=
  Option.some.inj ((compiled_iff.mpr a).symm.trans (compiled_iff.mpr b))

theorem pattern_abrupt (receiver : require m x = some i) (plain : m.read p = none)
    (fail : input r m p = some (.throwValue v,h)) :
    compile r m x p f = some (.raised v,h) :=
  compiled_iff.mpr (.branded receiver (.convert plain (.raised fail)))

theorem copy_readonly (receiver : require m x = some i) (other : m.read p = some old)
    (valid : r.classify old.source old.flags = some (.valid rule))
    (fail : Set r.call m.heap i RegExpExec.lastKey positiveZero (.object i) 1
      (.normal false,m.heap)) :
    compile r m x p .undef =
      some (.typeError,m.install i ⟨old.source,old.flags,rule⟩ m.heap) :=
  compiled_iff.mpr (.branded receiver (.clone other rfl
    (.valid valid ⟨_,_,fail,rfl⟩)))

end JsProof.Objects.RegExpRecompile
