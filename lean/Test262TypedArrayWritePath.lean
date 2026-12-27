import Test262TypedArrayWriteReadback

/-! OrdinarySet delegates to the typed-array [[Set]] on an inherited
miss. The Receiver stays fixed, even when it is the typed prototype
itself. Only all-missing ordinary prefixes are in this dispatch
fragment. A shadowing property requires a different rule. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects TypedArrays

variable {S : Type}

def path (c : Layout) (s : State S) (key : Key) : Nat → ObjectId → Bool
  | 0,_ => false
  | fuel+1,id =>
    if id = c.id then true
    else match s.heap.node id with
    | none => false
    | some o =>
      match o.own key,o.prototype with
      | none,some parent => path c s key fuel parent
      | _,_ => false

inductive Reaches (c : Layout) (s : State S) (key : Key) : Nat → ObjectId → Prop where
  | here : Reaches c s key (fuel+1) c.id
  | miss {id : ObjectId} : id ≠ c.id → s.heap.node id = some o → o.own key = none →
      o.prototype = some parent → Reaches c s key fuel parent → Reaches c s key (fuel+1) id

variable {c : Layout} {s : State S} {key : Key} {fuel id : Nat}

theorem Reaches.run (trace : Reaches c s key fuel id) : path c s key fuel id = true := by
  induction trace with
  | here => rw [path,ite_eq_left rfl]
  | miss different node own proto _ ih =>
    rw [path,ite_eq_right different,node];dsimp only;rw [own,proto];exact ih

theorem path_iff : path c s key fuel id = true ↔ Reaches c s key fuel id := by
  refine ⟨?_,Reaches.run⟩
  intro ok
  induction fuel generalizing id with
  | zero => cases ok
  | succ n ih =>
    by_cases same : id = c.id
    · rw [same];exact .here
    rw [path,ite_eq_right same] at ok
    cases node : s.heap.node id with
    | none => rw [node] at ok;cases ok
    | some o =>
      rw [node] at ok;dsimp only at ok
      cases own : o.own key with
      | some => rw [own] at ok;cases ok
      | none =>
        rw [own] at ok
        cases proto : o.prototype with
        | none => rw [proto] at ok;cases ok
        | some parent => rw [proto] at ok;exact .miss same node own proto (ih ok)

theorem Reaches.pad (trace : Reaches c s key fuel id) (extra : Nat) :
    Reaches c s key (fuel+extra) id := by
  induction trace with
  | here => rw [Nat.succ_add];exact .here
  | miss different node own parent _ ih =>
    rw [Nat.succ_add];exact .miss different node own parent ih

def send (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (fuel id : Nat) (key : Key) (value receiver : Objects.Value) :=
  if path c s key fuel id then setIndexed hook call c s key value receiver else none

def Sent (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (fuel id : Nat) (key : Key) (value receiver : Objects.Value) (out : Outcome S Bool) :=
  Reaches c s key fuel id ∧
    ∃ n, TypedArrayIndex.Classified key (.numeric n) ∧ SetAt hook call c s key n value receiver out

variable {hook : Primitive S} {call : Calls S} {v receiver : Objects.Value} {out : Outcome S Bool}

theorem send_iff : send hook call c s fuel id key v receiver = some out ↔
    Sent hook call c s fuel id key v receiver out := by
  rw [send,Sent,← path_iff,← indexed_iff]
  cases path c s key fuel id
  · exact ⟨(fun bad => by cases bad),(fun bad => by cases bad.1)⟩
  · exact ⟨fun ok => ⟨rfl,ok⟩,fun ok => ok.2⟩

theorem Sent.unique (left : Sent hook call c s fuel id key v receiver out)
    (right : Sent hook call c s n id key v receiver out') : out = out' :=
  Option.some.inj ((indexed_iff.mpr left.2).symm.trans (indexed_iff.mpr right.2))

theorem no_conversion (different : receiver ≠ .object c.id)
    (a b : Primitive S) (one two : Calls S) (fuel id : Nat) (key : Key) (v : Objects.Value) :
    send a one c s fuel id key v receiver = send b two c s fuel id key v receiver := by
  rw [send,send]
  suffices same : setIndexed a one c s key v receiver = setIndexed b two c s key v receiver by rw [same]
  rw [setIndexed,setIndexed]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some kind =>
    cases kind with
    | ordinary => rfl
    | numeric n =>
      change setAt a one c s key n v receiver = setAt b two c s key n v receiver
      rw [setAt,setAt,ite_eq_right different,ite_eq_right different]
      cases entry : (c.snapshot s).descriptor n with
      | none => rfl
      | some d =>
        obtain ⟨_,_,rfl⟩ := TypedArrayIndex.descriptor_iff.mp entry
        rfl

end JsProof.Test262.TypedArrayWrite
