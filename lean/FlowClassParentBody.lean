import FlowClassParentSite
import Test262ClassSuperBody

/-! Unlike a lookup at the receiver, both super accesses search
    above the child. The getter and parent method each verify this.
    The second access starts in the post-getter heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)

def getter (s : Site) (p : Trial) : Dispatcher := fun fn self args =>
  if fn == s.getter && decide (self = .object s.scope.self) && args.isEmpty then
    .done (.normal (num p.parentGetter))
  else .done (.throwValue .undef)

theorem getter_iff (s p) : Flow.OrdinaryAccess.Dispatches machine (getter s p) (hooks s p).calls := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  unfold getter hooks
  dsimp only
  cases (fn == s.getter && decide (self = .object s.scope.self) && args.isEmpty) <;> rfl

def parent (s : Site) (p : Trial) (fn self : V) : Code Answer :=
  insist (decide (fn = .object s.method)) <|
    insist (decide (self = .object s.scope.self)) (.done (.normal (num p.parentMethod)))

theorem parent_iff (s p fn self) :
    Implements machine (parent s p fn self) (fun h => invoke s p h fn self) := by
  intro h out t
  rw [Flow.Linear.runs_iff]
  unfold parent invoke
  cases decide (fn = .object s.method) <;>
    cases decide (self = .object s.scope.self) <;> rfl

def superCall (s : Site) (p : Trial) : Code Answer :=
  Flow.OrdinarySuper.call (hooks s p) (getter s p) s.scope.home
    (.done (.normal (.object s.scope.self)))
    (.done (.normal (.primitive (.text methodName.text)))) (parent s p)

theorem super_effect (s p h) :
    effect (superCall s p) h = Objects.SuperRef.call (hooks s p) s.scope.home
      s.scope.receiver methodName.index (invoke s p) h :=
  effect_of_implements (Flow.OrdinarySuper.call_iff s.scope.home (getter_iff s p)
    (Implements.done _) (Implements.done _) (parent_iff s p)) h

def body (s : Site) (p : Trial) : Code V :=
  insist p.child.before <|
    (SuperMethod.MethodFlow.read (hooks s p) (getter s p) s.scope getterName).bind fun
      | .normal a =>
        insist (decide (a = num p.expectedGetter)) <|
          (superCall s p).bind fun
            | .normal b => insist (p.child.after b) (.done b)
            | _ => .blocked "super method failed"
      | _ => .blocked "super getter failed"

theorem body_effect (s p h) :
    effect (body s p) h = s.body p h := by
  unfold body Site.body
  cases p.child.before
  · rfl
  change effect (Flow.Plan.bind _ _) h = _
  rw [sequence,SuperMethod.MethodFlow.read_effect (getter_iff s p)]
  cases Objects.SuperRef.evaluate (hooks s p) s.scope.home s.scope.receiver getterName.index h with
  | none => rfl
  | some r =>
    rcases r with ⟨status,u⟩
    cases status with
    | normal a =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (a = num p.expectedGetter)
      · rfl
      change effect (Flow.Plan.bind _ _) u = _
      rw [sequence,super_effect]
      cases Objects.SuperRef.call (hooks s p) s.scope.home s.scope.receiver
          methodName.index (invoke s p) u with
      | none => rfl
      | some r =>
        rcases r with ⟨out,t⟩
        cases out with
        | normal b =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases p.child.after b <;> rfl
        | _ => rfl
    | _ => rfl

theorem body_iff {s p h v t} :
    Flow.Runs machine (body s p) h v t ↔ Body s p h v t := by
  rw [Flow.Linear.runs_iff,body_effect,ClassSuper.body_iff]

end JsProof.Test262.ClassSuper.ParentFlow
