import Test262SmMethodYieldHistory

/-!
Retain the first generator method across three calls for the own prototype test. Strict methods distinguish suspension from return even when both expose the same value. A final generator has a prototype yet lacks the internal constructor method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open GeneratorControl (Flow)

def proto (h : Store) (owner f : Nat) (expected : Bool) : Option Unit := do
  let () ← verify h owner "g" (.object f)
  let () ← verify h f "hasOwnProperty" (.object 11)
  let o ← h.node f
  guard (decide ((o.own (key "prototype")).isSome = expected))

def Asked (h : Store) (owner f : Nat) (expected : Bool) :=
  Indexed.read h owner (key "g") = some (.object f) ∧
  Indexed.read h f (key "hasOwnProperty") = some (.object 11) ∧
  ∃ o, h.node f = some o ∧ (o.own (key "prototype")).isSome = expected

theorem proto_iff {h owner f expected} : proto h owner f expected = some () ↔ Asked h owner f expected := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,g,ok⟩ := unpack ok
    obtain ⟨⟨⟩,method,ok⟩ := unpack ok
    obtain ⟨o,slot,equal⟩ := unpack ok
    exact ⟨verify_iff.mp g,verify_iff.mp method,o,slot,of_decide_eq_true (guarded equal)⟩
  · rintro ⟨g,method,_,slot,equal⟩
    exact repack (verify_iff.mpr g) (repack (verify_iff.mpr method)
      (repack slot (held (decide_eq_true equal))))

def first (h : Store) (r : Row) : Option Store := do
  let (i,s) ← openIterator h "g" 0
  let t ← iterate r i s
  let () ← proto t h.nodes.length (methodId h) r.proto
  pure t

def First (h : Store) (r : Row) (t : Store) :=
  ∃ i s, Open h "g" 0 i s ∧ Iterated r i s t ∧ Asked t h.nodes.length (methodId h) r.proto

theorem first_iff {h r t} : first h r = some t ↔ First h r t := by
  constructor
  · intro ok
    obtain ⟨⟨i,s⟩,install,ok⟩ := unpack ok
    obtain ⟨_,steps,ok⟩ := unpack ok
    obtain ⟨⟨⟩,look,done⟩ := unpack ok
    cases done
    exact ⟨i,s,opened_iff.mp install,iterate_iff.mp steps,proto_iff.mp look⟩
  · rintro ⟨_,_,hit,steps,look⟩
    exact repack (opened_iff.mpr hit) (repack (iterate_iff.mpr steps) (repack (proto_iff.mpr look) rfl))

def strictBody (returns : Bool) (x : Unary) : Body :=
  if returns then .stop (.returned (num x.input)) else yielding (num x.input) (fun _ => .stop .normal)

def enter (h : Store) (returns : Bool) (x : Unary) : State := ⟨.start (strictBody returns x),h⟩

def single (returns : Bool) (x : Unary) (h : Store) : Option Store := do
  let (i,s) ← openIterator h "b" 1
  let (j,u) ← next i (enter s returns x) .undef
  let () ← verify u.store j "value" (num x.expected)
  pure u.store

def Single (returns : Bool) (x : Unary) (h t : Store) :=
  ∃ i s j u, Open h "b" 1 i s ∧ Advanced i (enter s returns x) .undef j u ∧
    Indexed.read u.store j IteratorResult.valueKey = some (num x.expected) ∧
    u.phase.status = (if returns then .completed else .suspendedYield) ∧
    IteratorResult.Created s 0 (num x.input) returns j u.store ∧ t = u.store

theorem strict_result {returns x i s j u} (ok : Advanced i (enter s returns x) .undef j u) :
    u.phase.status = (if returns then .completed else .suspendedYield) ∧
    IteratorResult.Created s 0 (num x.input) returns j u.store := by
  have hit := GeneratorPause.observed_iff.mpr ok.trace
  cases returns <;> cases hit <;> exact ⟨rfl,IteratorResult.created _ _ _ _⟩

theorem single_iff {returns x h t} : single returns x h = some t ↔ Single returns x h t := by
  constructor
  · intro ok
    obtain ⟨⟨i,s⟩,install,ok⟩ := unpack ok
    obtain ⟨⟨j,u⟩,step,ok⟩ := unpack ok
    obtain ⟨⟨⟩,read,done⟩ := unpack ok
    cases done
    have hit := next_iff.mp step
    exact ⟨i,s,j,u,opened_iff.mp install,hit,verify_iff.mp read,(strict_result hit).1,
      (strict_result hit).2,rfl⟩
  · rintro ⟨_,_,_,_,install,step,read,_,_,rfl⟩
    exact repack (opened_iff.mpr install) (repack (next_iff.mpr step)
      (repack (verify_iff.mpr read) rfl))

def readMethod (owner : Nat) : CallSequence.Action Unit V := fun h =>
  Objects.get deny h owner (key "g") (.object owner) h.nodes.length

-- The only possible target of new is a generator method. Retain its
-- source body as a parameter. Rejection occurs before any body action.
def refuse (h : Store) (_literal : Nat) : Option Store := do
  let t ← install h "g" 0
  let (.typeError,u) ← CallSequence.construct SmClassReject.constructors t
    (readMethod h.nodes.length) [] | none
  pure u

def Refused (h t : Store) := Installed h "g" 0 t ∧
    CallSequence.Constructed SmClassReject.constructors t (readMethod h.nodes.length) [] (.typeError,t)

theorem Installed.failed {h t} (ok : Installed h "g" 0 t) :
    CallSequence.construct SmClassReject.constructors t (readMethod h.nodes.length) [] =
      some (.typeError,t) := by
  unfold CallSequence.construct readMethod
  rw [get_iff.mp (Indexed.get_data ok.read deny)]
  rfl

theorem refuse_iff {h n t} : refuse h n = some t ↔ Refused h t := by
  constructor
  · intro ok
    obtain ⟨_,created,ok⟩ := unpack ok
    have hit := install_iff.mp created
    rw [hit.failed] at ok
    cases ok
    exact ⟨hit,CallSequence.construct_iff.mp hit.failed⟩
  · rintro ⟨created,failed⟩
    exact repack (install_iff.mpr created) (repack (CallSequence.construct_iff.mpr failed) rfl)

end JsProof.Test262.SmMethodYield
