import Test262ClassPrivateClosedRead

/-!
Ordinary [[Extensible]] controls public property creation. ES2025
PrivateFieldAdd and PrivateMethodOrAccessorAdd check the private name,
not [[Extensible]]. The only possible web-host veto is excluded here
because these receivers are ordinary objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

open Classes (install findSlot putSlot privateRead privateWrite applyCode)
open Objects.Integrity (ordinary close)
open Objects.Properties (Fields)

variable {h t : World} {i : ObjectId} {o : Object} {a : Address}

theorem prevent (live : h.node i = some o) :
    ordinary.prevent h i = some (.normal true,h.setNode i (close o)) ∧
    (h.setNode i (close o)).node i = some (close o) ∧ (close o).extensible = false ∧
    (h.setNode i (close o)).extra = h.extra := by
  refine ⟨?_,Heap.node_setNode live _,rfl,rfl⟩
  dsimp only [ordinary]
  rw [live]
  rfl

theorem public_blocked {k : Key} (inactive : o.extensible = false) (missing : o.own k = none)
    (fields : Fields) : Objects.Properties.define o k fields = none := by
  cases eq : Objects.Properties.define o k fields with
  | none => rfl
  | some _ =>
    have yes := ((Objects.Properties.create_iff missing).mp eq).2.1
    cases inactive.symm.trans yes

theorem private_permitted (s : Slot) (free : findSlot h a = none) :
    install h a s = (.normal (),putSlot h a s) ∧
    findSlot (putSlot h a s) a = some s ∧
    (putSlot h a s).nodes = h.nodes := by
  refine ⟨?_,Classes.find_put _ _ _,rfl⟩
  rw [install,free]

theorem private_duplicate (s : Slot) {old} (present : findSlot h a = some old) :
    install h a s = (.typeError,h) := by rw [install,present]

theorem private_after_prevent (node : h.node a.receiver = some o)
    (free : findSlot h a = none) (s : Slot) :
    ∃ before after, ordinary.prevent h a.receiver = some (.normal true,before) ∧
      install before a s = (.normal (),after) ∧ findSlot after a = some s ∧
      after.node a.receiver = some (close o) ∧ (close o).extensible = false := by
  obtain ⟨blocked,current,closed,_⟩ := prevent node
  let u := h.setNode a.receiver (close o)
  have unbranded : findSlot u a = none := free
  obtain ⟨add,member,_⟩ := private_permitted s unbranded
  exact ⟨_,_,blocked,add,member,current,closed⟩

def field : Classes.Field := ⟨"val",true,.value (.literal .undef)⟩
def address (i ctor : ObjectId) : Address := ⟨i,ctor,"val"⟩
def value (n : Nat) := Datum.number (.ofNat n)

def installWrite (h : World) (i ctor : ObjectId) (n : Nat) : Option World := do
  let (.normal (),u) ← Classes.defineField i ctor field .undef h | none
  let (.normal _,t) ← privateWrite (applyCode 1) u (address i ctor) (value n) | none
  return t

def Updated (h : World) (i ctor : ObjectId) (n : Nat) (t : World) : Prop :=
  let a := address i ctor
  ∃ u, findSlot h a = none ∧ Classes.defineField i ctor field .undef h = some (.normal (),u) ∧
    findSlot u a = some (.field .undef) ∧
    privateWrite (applyCode 1) u a (value n) = some (.normal (value n),t) ∧
    privateRead (applyCode 1) t a = some (.normal (value n),t) ∧
    findSlot t a = some (.field (value n)) ∧ t.nodes = h.nodes

variable {ctor : ObjectId} {n : Nat}

theorem update_iff : installWrite h i ctor n = some t ↔ Updated h i ctor n t := by
  let a := address i ctor
  constructor
  · intro ok
    cases present : findSlot h a with
    | some x =>
      have fails : Classes.defineField i ctor field .undef h = some (.typeError,h) :=
        congrArg some (private_duplicate _ present)
      rw [installWrite,fails] at ok
      cases ok
    | none =>
      let u := putSlot h a (.field .undef)
      let w := putSlot u a (.field (value n))
      have add : Classes.defineField i ctor field .undef h = some (.normal (),u) :=
        congrArg some (private_permitted _ present).1
      have held : findSlot u a = some (.field .undef) := Classes.find_put _ _ _
      have write : privateWrite (applyCode 1) u a (value n) = some (.normal (value n),w) := by
        rw [privateWrite,held]
      have same : installWrite h i ctor n = some w := repack add (repack write rfl)
      rw [Option.some.inj (ok.symm.trans same)]
      refine ⟨_,present,add,held,write,?_,Classes.find_put _ _ _,rfl⟩
      rw [privateRead,show findSlot w a = some (.field (value n)) from Classes.find_put _ _ _]
  · rintro ⟨_,_,add,_,write,_⟩
    exact repack add (repack write rfl)
end JsProof.Test262.ClassPrivateClosed
