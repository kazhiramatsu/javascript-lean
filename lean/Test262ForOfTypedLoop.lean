import Test262ForOfTypedImage

/-!
Use the common for-of engine. A successful body compares the current
element to the head of a shifting queue and then performs the optional
write before allowing another pull. Exhaustion requires that all four
expected values were consumed and that the final counter matches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

structure Edit where
  index : Nat
  value : Nat
  deriving DecidableEq, Lean.ToExpr

def applyEdit (e : Option Edit) (xs : List Nat) : List Nat :=
  match e with
  | none => xs
  | some w => change w.value xs w.index

def allowed (f : Field) (count : Nat) : Option Edit → Bool
  | none => true
  | some e => decide (e.index < count) && supported f e.value

def Action (a : Fixed) (f : Field) (little : Bool) (e : Option Edit) (h k : Bytes) : Prop :=
  match e with
  | none => h = k
  | some w => Writes a f little w.index w.value h k

theorem update {a f little e xs h}
    (valid : allowed f (Fixed.count a) e = true) (prior : Mirrors a f little xs h) :
    ∃ k, Action a f little e h k ∧ Mirrors a f little (applyEdit e xs) k := by
  cases e with
  | none => exact ⟨h,rfl,prior⟩
  | some w =>
    rw [allowed,Bool.and_eq_true] at valid
    obtain ⟨k,write⟩ := write_exists prior.kind valid.2 (of_decide_eq_true valid.1) little h
    exact ⟨k,write,prior.changed write⟩

structure Program where
  field : Field
  values : List Nat
  expected : List Nat
  edit : Option Edit
  count : Nat
  deriving DecidableEq, Lean.ToExpr

def Program.safe (p : Program) :=
  p.values.all (supported p.field) && allowed p.field p.values.length p.edit

structure State where
  table : List Nat
  index : Nat
  expected : List Nat
  observations : List (Scalar × Nat)
  deriving DecidableEq

def Program.start (p : Program) : State := ⟨p.values,0,p.expected,[]⟩

def pull (s : State) : Pull × State :=
  match cell s.table s.index with
  | none => (.done,s)
  | some x => (.item (.num x),s)

def State.advance (s : State) (e : Option Edit) (x : Scalar) (n : Nat)
    (rest : List Nat) : State :=
  ⟨applyEdit e s.table,s.index+1,rest,s.observations ++ [(x,n)]⟩

def executeBody (e : Option Edit) (x : Scalar) (s : State) : Exit × State :=
  match s.expected with
  | [] => (.raised (.test none),s)
  | n :: rest =>
    if Harness.same x.datum (datum n) then
      (.normal (some (.num (s.index+1))),s.advance e x n rest)
    else (.raised (.test none),s)

def engine (e : Option Edit) : Engine State :=
  ⟨pull,executeBody e,⟨fun s => (.absent,s),fun s => (.thrown .typeError,s)⟩⟩

def Program.eval (p : Program) : Option (Final State) :=
  if p.safe then pump (engine p.edit) [] (p.values.length+1) .undef p.start else none

def Program.valid (p : Program) (answer : Final State) :=
  decide (answer.why = .exhausted) && answer.state.expected.isEmpty &&
    sameNat answer.state.index p.count

variable {p : Program} {e : Option Edit} {s t : State} {x : Scalar}

theorem fetched (h : pull s = (.item x,t)) :
    ∃ n, cell s.table s.index = some n ∧ x = .num n ∧ t = s := by
  rw [pull] at h
  cases c : cell s.table s.index with
  | none => rw [c] at h; cases h
  | some n => rw [c] at h; cases h; exact ⟨n,rfl,rfl,rfl⟩

theorem successful {out} (h : executeBody e x s = (out,t))
    (continued : Exit.continues out [] = true) :
    ∃ n rest, s.expected = n :: rest ∧ x.datum = datum n ∧
      t = s.advance e x n rest := by
  rw [executeBody] at h
  cases eq : s.expected with
  | nil => rw [eq] at h; cases h; cases continued
  | cons n rest =>
    rw [eq] at h
    dsimp only at h
    cases test : Harness.same x.datum (datum n) with
    | false => rw [test] at h; cases h; cases continued
    | true =>
      rw [test] at h
      cases h
      exact ⟨n,rest,rfl,(Harness.same_iff _ _).mp test,rfl⟩

theorem execution {r} (ran : p.eval = some r) (yes : p.valid r = true) :
    p.values.all (supported p.field) = true ∧ allowed p.field p.values.length p.edit = true ∧
    (∃ n v, Prefix (engine p.edit) [] n .undef p.start v r.state ∧
      cell r.state.table r.state.index = none ∧ r.exit = .normal (some v)) ∧
    r.state.expected = [] ∧ datum r.state.index = datum p.count := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true] at yes
  rw [Program.eval] at ran
  split at ran
  · rename_i safe
    rw [Program.safe,Bool.and_eq_true] at safe
    obtain ⟨_,_,history⟩ := sound ran
    obtain ⟨n,v,z,_,pre,done⟩ := history.effects
    rw [Last,of_decide_eq_true yes.1.1] at done
    obtain ⟨load,out⟩ := done
    change pull z = (.done,r.state) at load
    rw [pull] at load
    cases last : cell z.table z.index with
    | some x => rw [last] at load; cases load
    | none =>
      rw [last] at load
      have same : z = r.state := congrArg Prod.snd load
      subst z
      have empty : r.state.expected = [] := by
        have h := yes.1.2
        cases rest : r.state.expected with
        | nil => rfl
        | cons => rw [rest] at h; cases h
      exact ⟨safe.1,safe.2,⟨n,v,pre,last,out⟩,empty,numeric yes.2⟩
  · cases ran

end JsProof.Test262.ForOf.Typed
