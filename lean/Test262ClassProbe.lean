import Test262ClassCall
import Test262PropertyHelper

/- Ordinary class fields and methods verified by propertyHelper.js.
   An accepted own data property is writable and configurable. The
   helper's successful assignment is reversed, then its deletion survives
   into the rest of the script. The target identity never changes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithProperties
open Values Objects

structure Target where
  name : String
  prototype : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.id (t : Target) (h : Store) : Option ObjectId :=
  if t.prototype then (lookup t.name h.extra.classes).map Installed.proto else bound h t.name

structure Request where
  target : Target
  key : Text
  expected : Option Datum
  enumerable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.matches (r : Request) (old : Objects.Value) : Bool :=
  match r.expected with
  | some x => Properties.same (.primitive x) old
  | none => true

-- The helper chooses these two literal strings in its default branch.
-- Numeric and BigInt trials require additional arithmetic rules.
def trial : Objects.Value → Option Objects.Value
  | .primitive (.number _) | .primitive (.big _) | .symbol _ => none
  | old =>
    let unlikely := Objects.Value.primitive (.text ((bytes "unlikelyValue").map Char.toNat))
    let alternate := Objects.Value.primitive (.text ((bytes "unlikelyValue2").map Char.toNat))
    if old = unlikely then some alternate else some unlikely

theorem trial_different {old test : Objects.Value} (selected : trial old = some test) :
    old ≠ test := by
  unfold trial at selected
  split at selected
  · cases selected
  · cases selected
  · cases selected
  · dsimp only at selected
    split at selected
    · rename_i hit
      cases selected
      rw [hit]
      decide
    · rename_i miss
      cases selected
      exact miss

def trip (h : Store) (i : ObjectId) (o : Object) (k : Key) (old test : Objects.Value)
    (enumerable : Bool) : Store :=
  let changed := o.put k (.data test true enumerable true)
  let restored := changed.put k (.data old true enumerable true)
  let ready := (h.setNode i changed).setNode i restored
  ready.setNode i (restored.erase k)

-- This relation also covers an enumerable own instance field. The same
-- operational write, readback, restoration and delete are required for
-- either value of the enumerable flag.
def Probe (call : Calls Memory) (h : Store) (i : ObjectId) (k : Key)
    (old test : Objects.Value) (enumerable : Bool) (after : Store) : Prop :=
  ∃ original ready restored final,
    h.node i = some original ∧ original.own k = some (.data old true enumerable true) ∧
    Get call h i k (.object i) 1 (.normal old,h) ∧
    (Properties.Enumerates h i k ↔ enumerable = true) ∧
    Properties.WriteProbe call h i k old test true ready ∧
    ready.node i = some restored ∧ restored.own k = some (.data old true enumerable true) ∧
    Properties.delete ready i k = some (.normal true,after) ∧
    after.node i = some final ∧ final.own k = none

theorem Probe.hidden {call : Calls Memory} {h after : Store} {i : ObjectId} {k : Key}
    {old test : Objects.Value} (p : Probe call h i k old test false after) :
    Properties.Probed call h i k old test true after := by
  obtain ⟨original,ready,restored,final,node,own,get,visible,rest⟩ := p
  exact ⟨original,ready,restored,final,node,own,get,
    fun present => Bool.false_ne_true (visible.mp present),rest⟩

theorem trip_probe (call : Calls Memory) {h : Store} {i : ObjectId} {o : Object}
    {key : Text} {old : Objects.Value} {e : Bool}
    (node : h.node i = some o) (own : o.own (.string key) = some (.data old true e true))
    (test : Objects.Value) :
    Probe call h i (.string key) old test e (trip h i o (.string key) old test e) := by
  have visible : Properties.Enumerates h i (.string key) ↔ e = true := by
    cases e with
    | false =>
      constructor
      · exact fun hit => False.elim (Properties.hidden node own hit)
      · intro eq; cases eq
    | true => exact ⟨fun _ => rfl,fun _ => .own node own rfl⟩
  let k := Key.string key
  let c := o.put k (.data test true e true)
  let changed := h.setNode i c
  let r := c.put k (.data old true e true)
  let ready := changed.setNode i r
  have next : changed.node i = some c := Heap.node_setNode node _
  have hit : c.own k = some (.data test true e true) := o.own_put _ _
  have back : ready.node i = some r := Heap.node_setNode next _
  have again : r.own k = some (.data old true e true) := c.own_put _ _
  have writes : Properties.WriteProbe call h i k old test true ready :=
    ⟨changed,test,⟨_,.own node own,.data (.replace node own)⟩,
      ⟨_,.own next hit,.data⟩,(Properties.same_iff _ _).mpr rfl,
      .inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩
  obtain ⟨deleted,last,missing⟩ := Properties.delete_present back again rfl
  exact ⟨o,ready,r,_,node,own,⟨_,.own node own,.data⟩,visible,writes,
    back,again,deleted,last,missing⟩

def verify (r : Request) (h : Store) : Option Store := do
  let i ← r.target.id h
  let o ← h.node i
  let .data old true e true ← o.own (.string r.key) | none
  let test ← trial old
  if r.enumerable == e && r.matches old then some (trip h i o (.string r.key) old test e)
  else none

def Verified (r : Request) (h after : Store) : Prop :=
  ∃ i old test, r.target.id h = some i ∧ r.matches old = true ∧ trial old = some test ∧
    old ≠ test ∧ after.extra = h.extra ∧
    ∀ call, Probe call h i (.string r.key) old test r.enumerable after

private theorem nextValue {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem verify_sound {r : Request} {h after : Store} (done : verify r h = some after) :
    Verified r h after := by
  unfold verify at done
  obtain ⟨i,found,done⟩ := nextValue done
  obtain ⟨o,node,done⟩ := nextValue done
  obtain ⟨entry,own,done⟩ := nextValue done
  cases entry with
  | accessor => cases done
  | data old w e c =>
    cases w with
    | false => cases done
    | true =>
      cases c with
      | false => cases done
      | true =>
        change (trial old >>= fun test =>
          if r.enumerable == e && r.matches old then
            some (trip h i o (.string r.key) old test e)
          else none) = some after at done
        obtain ⟨test,choice,done⟩ := nextValue done
        cases ok : r.enumerable == e && r.matches old with
        | false => rw [ok] at done; cases done
        | true =>
          rw [ok] at done
          simp only [Bool.and_eq_true,beq_iff_eq] at ok
          obtain ⟨eq,matchValue⟩ := ok
          have result : trip h i o (.string r.key) old test e = after := Option.some.inj done
          subst after
          refine ⟨i,old,test,found,matchValue,choice,trial_different choice,rfl,?_⟩
          intro call
          rw [eq]
          exact trip_probe call node own test

theorem Verified.deleted {r : Request} {h after : Store} (ok : Verified r h after) :
    ∃ i last, r.target.id h = some i ∧ after.node i = some last ∧
      last.own (.string r.key) = none ∧ after.extra = h.extra := by
  obtain ⟨i,old,test,found,_,_,_,frame,run⟩ := ok
  obtain ⟨_,_,_,last,_,_,_,_,_,_,_,_,done,missing⟩ :=
    run (fun _ _ _ state => (.typeError,state))
  exact ⟨i,last,found,done,missing,frame⟩

end JsProof.Test262.Classes.WithProperties
