import Test262ClassPrivateBaseSyntax

/-!
GetValue and PutValue both apply ToObject to a private field base.
Nullish values fail there. Every non-nullish primitive receives a fresh
wrapper. Private lookup never follows that wrapper's prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def Input.value (serial : Nat) : Input → V
  | .data d => .primitive d
  | .symbol _ => .symbol serial

/-- Only private slots and the wrapper's own data are observable.
No private operation uses a wrapper's prototype or @@toPrimitive. -/
def realm : Boxing.Realm Memory := ⟨0,fun _ => none,fun m _ _ => m⟩

def addr (receiver owner : ObjectId) : Address := ⟨receiver,owner,"p"⟩

def operation (h : World) (a : Address) : Option Datum → Option (Outcome Memory V)
  | none => CompoundPrivate.read h a
  | some d => (Classes.privateWrite CompoundPrivate.applyCode h a d).map
      (fun out => out.map Objects.Value.primitive)

def evaluate (h : World) (owner serial : Nat) (q : Query) : Option (Outcome Memory V) := do
  let out ← Lineage.coerce realm h (q.receiver.value serial)
  out.bind fun obj t => operation t (addr obj owner) q.value

def failure (h : World) (owner serial : Nat) (q : Query) : Option World := do
  guard (decide (Classes.findSlot h (addr h.nodes.length owner) = none))
  let (.typeError,t) ← evaluate h owner serial q | none
  return t

def Failed (h : World) (owner serial : Nat) (q : Query) (t : World) :=
  let v := q.receiver.value serial
  Classes.findSlot h (addr h.nodes.length owner) = none ∧
    ((Lineage.Nullish v ∧ h = t) ∨
      (Assign.toObject v = Assign.ask (.box v) ∧ ∃ o, Assign.wrapper realm.wrapperPrototype v = some o ∧
        t = (h.allocate o).2 ∧ h.node h.nodes.length = none ∧
        t.node h.nodes.length = some o ∧ Classes.findSlot t (addr h.nodes.length owner) = none))

variable {h t : World} {owner serial : Nat} {q : Query} {a : Address} {input : Input}
  {o : Object} {v : V}

theorem dichotomy (input : Input) (serial : Nat) :
    let v := input.value serial
    Lineage.Nullish v ∨ Assign.toObject v = Assign.ask (.box v) := by
  cases input with
  | symbol => exact .inr rfl
  | data d =>
    cases d with
    | undef => exact .inl (.inl rfl)
    | null => exact .inl (.inr rfl)
    | _ => exact .inr rfl

theorem wrong_brand (missing : Classes.findSlot h a = none) (d : Option Datum) :
    operation h a d = some (.typeError,h) := by
  cases d with
  | none => rw [operation,CompoundPrivate.read,missing,Classes.privateRead,missing];rfl
  | some value =>
    rw [operation,(Classes.wrong_brand CompoundPrivate.applyCode h a value missing).2.1];rfl

theorem nullish (n : Lineage.Nullish (q.receiver.value serial)) (h : World) (owner : ObjectId) :
    evaluate h owner serial q = some (.typeError,h) := by
  unfold evaluate
  rcases n with n | n <;> rw [n] <;> rfl

theorem boxed (request : Assign.toObject v = Assign.ask (.box v)) (h : World) :
    Lineage.coerce realm h v = (Assign.wrapper realm.wrapperPrototype v).map fun o =>
      (.normal h.nodes.length,(h.allocate o).2) := by
  rw [Lineage.coerce,Boxing.run]
  dsimp only [Boxing.fresh]
  rw [request,Assign.ask,Assign.Plan.run,Assign.Request.invoke]
  cases built : Assign.wrapper realm.wrapperPrototype v with
  | none =>
    have missing : realm.ops.box h v = none := by
      change Assign.freshBox _ _ _ _ = _
      rw [Assign.freshBox,built];rfl
    rw [missing];rfl
  | some obj =>
    have made : realm.ops.box h v = some (.normal h.nodes.length,(h.allocate obj).2) := by
      change Assign.freshBox _ _ _ _ = _
      rw [Assign.freshBox,built];rfl
    rw [made];rfl

theorem primitive (request : Assign.toObject (q.receiver.value serial) =
    Assign.ask (.box (q.receiver.value serial)))
    (available : Assign.wrapper realm.wrapperPrototype (q.receiver.value serial) = some o)
    (missing : Classes.findSlot h (addr h.nodes.length owner) = none) :
    evaluate h owner serial q = some (.typeError,(h.allocate o).2) := by
  rw [evaluate,boxed request,available]
  exact wrong_brand (h := (h.allocate o).2) missing q.value

theorem failure_iff : failure h owner serial q = some t ↔ Failed h owner serial q t := by
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    have missing := of_decide_eq_true (guarded valid)
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    refine ⟨missing,?_⟩
    rcases dichotomy q.receiver serial with n | request
    · cases Option.some.inj ((nullish n h owner).symm.trans ran)
      exact .inl ⟨n,rfl⟩
    · cases available : Assign.wrapper realm.wrapperPrototype (q.receiver.value serial) with
      | none =>
        rw [evaluate,boxed request,available] at ran
        cases ran
      | some obj =>
        cases Option.some.inj ((primitive request available missing).symm.trans ran)
        exact .inr ⟨request,obj,rfl,rfl,h.allocate_fresh obj,h.node_allocate obj,missing⟩
  · rintro ⟨missing,branch⟩
    unfold failure
    refine repack (by rw [decide_eq_true missing];rfl) ?_
    rcases branch with ⟨n,rfl⟩ | ⟨request,_,available,rfl,_⟩
    · exact repack (nullish n h owner) rfl
    · exact repack (primitive request available missing) rfl
end JsProof.Test262.ClassPrivateBase
