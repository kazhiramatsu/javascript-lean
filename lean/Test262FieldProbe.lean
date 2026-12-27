import Test262FieldEnvironment
import NumberPrecision

/-!
Model the pinned verifyProperty helper on ordinary data properties.
It probes writability, restores the previous value, then deletes the
property. A symbol's enumerability skips the string-only for-in loop.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def neighbor : Nat → Nat
  | 0 => 1
  | n+1 => n

theorem numeric_trial {n : Nat} (small : n ≤ 2^53) :
    Number.ofNat n ≠ Number.ofNat (neighbor n) := by
  have next : neighbor n ≤ 2^53 := by
    cases n with
    | zero => decide
    | succ m => exact Nat.le_of_succ_le small
  intro eq
  have same := Number.natural_injective small next eq
  cases n with
  | zero => cases same
  | succ m => exact Nat.succ_ne_self m same

def trial (expected : Option Scalar) (old : Objects.Value) : Option Objects.Value :=
  match expected with
  | some (.natural n) =>
    if n ≤ 2^53 ∧ old = .primitive (.number (.ofNat n))
      then some (.primitive (.number (.ofNat (neighbor n))))
    else none
  | _ => WithProperties.trial old

theorem trial_different {expected old test} (ok : trial expected old = some test) :
    old ≠ test := by
  cases expected with
  | none => exact WithProperties.trial_different ok
  | some expr =>
    cases expr with
    | literal | variableName => exact WithProperties.trial_different ok
    | natural n =>
      rw [trial] at ok
      split at ok
      · rename_i exactNumber
        cases ok
        rw [exactNumber.2]
        intro same
        exact numeric_trial exactNumber.1 (Datum.number.inj (Objects.Value.primitive.inj same))
      · cases ok

def HelperEnumerable (h : Store) (id : ObjectId) (key : Key) : Prop :=
  match key with
  | .string _ => Properties.Enumerates h id key
  | .symbol _ => ∃ o d, h.node id = some o ∧ o.own key = some d ∧ d.enumerable = true

def Tested (call : Calls Memory) (h : Store) (id : ObjectId) (key : Key)
    (old test : Objects.Value) (enumerable : Bool) (after : Store) : Prop :=
  ∃ original ready restored final,
    h.node id = some original ∧ original.own key = some (.data old true enumerable true) ∧
    Get call h id key (.object id) 1 (.normal old,h) ∧
    (HelperEnumerable h id key ↔ enumerable = true) ∧
    Properties.WriteProbe call h id key old test true ready ∧
    ready.node id = some restored ∧ restored.own key = some (.data old true enumerable true) ∧
    Properties.delete ready id key = some (.normal true,after) ∧
    after.node id = some final ∧ final.own key = none

theorem Tested.text {call h id s old test e after}
    (p : Tested call h id (.string s) old test e after) :
    WithProperties.Probe call h id (.string s) old test e after := p

theorem trip_tested (call : Calls Memory) {h : Store} {id : ObjectId} {o : Object}
    {key : Key} {old : Objects.Value} {e : Bool} (node : h.node id = some o)
    (own : o.own key = some (.data old true e true)) (test : Objects.Value) :
    Tested call h id key old test e (WithProperties.trip h id o key old test e) := by
  cases key with
  | string _ => exact WithProperties.trip_probe call node own test
  | symbol sym =>
    let key := Key.symbol sym
    have visible : HelperEnumerable h id key ↔ e = true := by
      constructor
      · rintro ⟨found,d,here,look,flag⟩
        cases Option.some.inj (node.symm.trans here)
        cases Option.some.inj (own.symm.trans look)
        exact flag
      · exact fun flag => ⟨o,_,node,own,flag⟩
    let c := o.put key (.data test true e true)
    let changed := h.setNode id c
    let r := c.put key (.data old true e true)
    let ready := changed.setNode id r
    have first : changed.node id = some c := Heap.node_setNode node _
    have hit : c.own key = some (.data test true e true) := o.own_put _ _
    have back : ready.node id = some r := Heap.node_setNode first _
    have again : r.own key = some (.data old true e true) := c.own_put _ _
    have writes : Properties.WriteProbe call h id key old test true ready :=
      ⟨changed,test,⟨_,.own node own,.data (.replace node own)⟩,
        ⟨_,.own first hit,.data⟩,(Properties.same_iff _ _).mpr rfl,
        .inl ⟨rfl,⟨_,.own first hit,.data (.replace first hit)⟩⟩⟩
    obtain ⟨deleted,last,missing⟩ := Properties.delete_present back again rfl
    exact ⟨o,ready,r,_,node,own,⟨_,.own node own,.data⟩,visible,writes,
      back,again,deleted,last,missing⟩

def Probe.matches (p : Probe) (env : Env) (old : Objects.Value) : Bool :=
  match p.expected with
  | none => true
  | some expected => (expected.eval env).any (Properties.same old)

theorem Probe.matches_value {p : Probe} {env old value}
    (wants : p.expected = some value) (ok : p.matches env old = true) :
    value.eval env = some old := by
  rw [Probe.matches,wants] at ok
  change (value.eval env).any (Properties.same old) = true at ok
  cases got : value.eval env with
  | none => rw [got] at ok; cases ok
  | some v =>
    rw [got] at ok
    cases (Properties.same_iff old v).mp ok
    rfl

def Probe.run (p : Probe) (env : Env) (h : Store) : Option (Objects.Value × Store) := do
  let id ← p.site.target.id h
  let key ← p.site.label.resolve env
  let o ← h.node id
  let .data old true e true ← o.own key | none
  let test ← trial p.expected old
  if p.enumerable == e && p.matches env old then
    some (old,WithProperties.trip h id o key old test e)
  else none

def Probe.Verified (p : Probe) (env : Env) (h : Store) (old : Objects.Value)
    (after : Store) : Prop :=
  ∃ id key test, p.site.target.id h = some id ∧ p.site.label.resolve env = some key ∧
    p.matches env old = true ∧ trial p.expected old = some test ∧ old ≠ test ∧
    after.extra = h.extra ∧ ∀ call, Tested call h id key old test p.enumerable after

theorem Probe.verified {p : Probe} {env h old after} (ok : p.run env h = some (old,after)) :
    p.Verified env h old after := by
  rw [run] at ok
  obtain ⟨id,found,ok⟩ := splitBind ok
  obtain ⟨key,label,ok⟩ := splitBind ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  obtain ⟨d,own,ok⟩ := splitBind ok
  cases d with
  | accessor => cases ok
  | data v w e c =>
    cases w with
    | false => cases ok
    | true =>
      cases c with
      | false => cases ok
      | true =>
        change (trial p.expected v >>= fun test =>
          if p.enumerable == e && p.matches env v then
            some (v,WithProperties.trip h id o key v test e)
          else none) = some (old,after) at ok
        obtain ⟨test,chosen,ok⟩ := splitBind ok
        change (if p.enumerable == e && p.matches env v then
          some (v,WithProperties.trip h id o key v test e)
          else none) = some (old,after) at ok
        split at ok
        · rename_i valid
          cases ok
          rw [Bool.and_eq_true,beq_iff_eq] at valid
          refine ⟨id,key,test,found,label,valid.2,chosen,trial_different chosen,rfl,?_⟩
          intro call
          rw [valid.1]
          exact trip_tested call node own test
        · cases ok

theorem Probe.Verified.deleted {p : Probe} {env h old after}
    (ok : p.Verified env h old after) :
    ∃ id key o, p.site.target.id h = some id ∧ p.site.label.resolve env = some key ∧
      after.node id = some o ∧ o.own key = none ∧ after.extra = h.extra := by
  obtain ⟨id,key,_,found,label,_,_,_,same,run⟩ := ok
  obtain ⟨_,_,_,final,_,_,_,_,_,_,_,_,done,missing⟩ :=
    run (fun _ _ _ state => (.typeError,state))
  exact ⟨_,_,final,found,label,done,missing,same⟩
end JsProof.Test262.Classes.Fields
