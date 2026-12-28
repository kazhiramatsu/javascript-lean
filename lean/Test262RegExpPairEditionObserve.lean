import Test262RegExpPairEditionExec

/-! Pin the actual and expected primitive operands of a failed
SameValue assertion. Array comparison is supported on successful
length-two numeric pairs. The pinned compareArray helper is in
assert.js, with compareArray.js retained in the source metadata. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPairEdition
open Objects
open Values (Datum)
open StringScripts (World getter)
open RegExpExecArguments (read Saw saw)

inductive Verdict where
  | pass
  | mismatch (actual expected : Datum)

inductive Goal where
  | nonNull
  | own (k : Key) (expected : Datum)
  | cursor (expected : Datum)
  | length (expected : Datum)
  | pair (atIndex a b : Nat)
  deriving Lean.ToExpr

def assertion (h : World) (i : ObjectId) (k : Key) (d : Datum) : Option Verdict := do
  let (.primitive v,_) ← StringMutation.read h i k | none
  if Harness.same v d then some .pass else some (.mismatch v d)

inductive Compared (h : World) (i : ObjectId) (k : Key) (d : Datum) : Verdict → Prop where
  | equal : Saw h i k d → Compared h i k d .pass
  | different : Get getter h i k (.object i) 3 (.normal (.primitive a),h) →
      Harness.same a d = false → Compared h i k d (.mismatch a d)

theorem compared (ok : assertion h i k d = some result) : Compared h i k d result := by
  unfold assertion at ok
  obtain ⟨⟨value,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  have frame := RegExpExecReuse.preserved hit
  subst u
  cases value with
  | symbol | object => cases done
  | primitive a =>
    dsimp only at done
    cases same : Harness.same a d with
    | true =>
      rw [same] at done;cases done
      exact .equal ⟨a,StringMutation.read_iff.mp hit,same⟩
    | false =>
      rw [same] at done;cases done
      exact .different (StringMutation.read_iff.mp hit) same

def child (h : World) (i : ObjectId) (k : Key) : Option ObjectId := do
  let (.object j,_) ← StringMutation.read h i k | none
  return j

def Child (h : World) (i : ObjectId) (k : Key) (j : ObjectId) :=
  Get getter h i k (.object i) 3 (.normal (.object j),h)

theorem accessed (ok : child h i k = some j) : Child h i k j := by
  unfold child at ok
  obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  have frame := RegExpExecReuse.preserved hit
  subst u
  cases v <;> cases done
  exact StringMutation.read_iff.mp hit

def natural (n : Nat) := Datum.number (.ofNat n)

def comparePair (h : World) (j : ObjectId) (a b : Nat) :=
  (read h j Assign.lengthKey (natural 2) && read h j (Assign.indexKey 0) (natural a)) &&
    read h j (Assign.indexKey 1) (natural b)

def EqualPair (h : World) (j : ObjectId) (a b : Nat) :=
  Arrays.literal (some 1) [some (.primitive (natural a)),some (.primitive (natural b))] =
    some (RegExpIndices.pair 1 ⟨a,b⟩) ∧
  Saw h j Assign.lengthKey (natural 2) ∧ Saw h j (Assign.indexKey 0) (natural a) ∧
    Saw h j (Assign.indexKey 1) (natural b)

theorem pair_equal (ok : comparePair h j a b = true) : EqualPair h j a b := by
  obtain ⟨left,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,first⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨rfl,saw size,saw first,saw second⟩

def inspect (r : Reply) : Goal → Option Verdict
  | .nonNull => some .pass
  | .own k d => assertion r.heap r.result k d
  | .cursor d => assertion r.heap r.receiver RegExpExec.lastKey d
  | .length d => do
    let j ← child r.heap r.result RegExpIndices.key
    assertion r.heap j Assign.lengthKey d
  | .pair slot a b => do
    let i ← child r.heap r.result RegExpIndices.key
    let j ← child r.heap i (Assign.indexKey slot)
    if comparePair r.heap j a b then some .pass else none

inductive Observed (r : Reply) : Goal → Verdict → Prop where
  | nonNull : Objects.Value.object r.result ≠ .primitive .null → Observed r .nonNull .pass
  | own : Compared r.heap r.result k d v → Observed r (.own k d) v
  | cursor : Compared r.heap r.receiver RegExpExec.lastKey d v → Observed r (.cursor d) v
  | length : Child r.heap r.result RegExpIndices.key i →
      Compared r.heap i Assign.lengthKey d v → Observed r (.length d) v
  | pair : Child r.heap r.result RegExpIndices.key i →
      Child r.heap i (Assign.indexKey slot) j → EqualPair r.heap j a b →
      Observed r (.pair slot a b) .pass

theorem observed (ok : inspect r g = some v) : Observed r g v := by
  cases g with
  | nonNull => cases ok;exact .nonNull (by intro ne;cases ne)
  | own => exact .own (compared ok)
  | cursor => exact .cursor (compared ok)
  | length =>
    rw [inspect] at ok
    obtain ⟨i,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .length (accessed first) (compared rest)
  | pair =>
    rw [inspect] at ok
    obtain ⟨i,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,second,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next pass => cases last;exact .pair (accessed first) (accessed second) (pair_equal pass)
    next => cases last

theorem unequal (hit : Observed r g (.mismatch a b)) : Harness.same a b = false := by
  cases hit with
  | own result | cursor result | length _ result =>
    cases result with
    | different _ no => exact no

end JsProof.Test262.RegExpPairEdition
