import Test262SmTargetMethodsCycles

/-!
Evaluate each literal, static, constructor, and inherited-member phase from the Script, retaining the receiver of the final assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

def approved (p : Program) :=
  (decide (0 < p.count) && decide (p.count ≤ 2^53)) &&
  ((create p).isSome && (p.literal.ok && (p.statics.ok && p.protoGroup.ok)))

structure Observed (strict : Bool) (p : Program) (h t : Store) (i : Nat) : Prop where
  plain : Cycles p.count strict h 6 7 1 p.literal
  static : Cycles p.count true h 5 13 1 p.statics
  allocation : Allocation p h t i
  inherited : Cycles p.count true t i 10 2 p.protoGroup

def Runs (p : Program) :=
  (0 < p.count ∧ p.count ≤ 2^53) ∧ ∃ h, Created p h ∧
    ∀ strict, ∃ t i, Observed strict p h t i

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨n,limit⟩,valid,a,b,c⟩
    cases made : create p with
    | none => rw [made] at valid; cases valid
    | some h =>
      have start := create_iff.mp made
      obtain ⟨t,i,done⟩ := allocate start.ready limit
      exact ⟨⟨n,limit⟩,h,start,fun strict => ⟨t,i,
        ⟨(cycles_iff n limit start.ready.literal.direct).mp a,
         (cycles_iff n limit start.ready.statics.direct).mp b,done,
         (cycles_iff n limit (done.active.parent.inherited done.receiver)).mp c⟩⟩⟩
  · rintro ⟨⟨n,limit⟩,h,start,all⟩
    obtain ⟨t,i,done⟩ := all false
    have a := done.allocation
    exact ⟨⟨n,limit⟩,by rw [create_iff.mpr start];rfl,
      (cycles_iff n limit start.ready.literal.direct).mpr done.plain,
      (cycles_iff n limit start.ready.statics.direct).mpr done.static,
      (cycles_iff n limit (a.active.parent.inherited a.receiver)).mpr done.inherited⟩

-- The last iteration's assignment evaluates to the RHS, not the
-- setter return value or the boolean returned by [[Set]].
def assignment (p : Program) (t : Store) (i : Nat) : Option (Outcome Unit V) := do
  let rhs := num p.protoGroup.assigned
  let (.normal true,u) ← Objects.set (respond 12 i [rhs]) t i
    (key p.protoGroup.body.accessor) rhs (.object i) 2 | none
  pure (.normal rhs,u)

theorem Runs.last {p} (ok : Runs p) (strict : Bool) :
    ∃ h t i, Created p h ∧ Observed strict p h t i ∧
      i = h.nodes.length + p.count ∧ t.nodes.length = i + 1 ∧
      assignment p t i = some (.normal (num p.protoGroup.assigned),t) := by
  obtain ⟨⟨n,limit⟩,h,made,all⟩ := ok
  obtain ⟨t,i,obs⟩ := all strict
  have done := (repeat_iff n limit).mp obs.inherited.writes
  exact ⟨h,t,i,made,obs,obs.allocation.count.1,obs.allocation.count.2,
    repack (set_iff.mp done.written) rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTargetMethods
