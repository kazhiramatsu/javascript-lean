import Test262PromiseBirthConstruct

/-!
Relational constructor rules expose the actual OrdinaryGet derivation and state, including abrupt lookup. Both directions preserve the receipt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
open Objects (ObjectId)
open GeneratorMeta (Store)
open PromiseSurface (proto)

def State.Read (s : State) (i : ObjectId) (out : Objects.Outcome Unit V) : Prop :=
  Objects.Get s.call s.world.heap i prototypeKey (.object i) 1 out

inductive Construct (strict : Bool) (s : State) (q : Request) : Receipt → Prop where
  | missing : s.resolve q.site = some none →
    Construct strict s q {after := s,event := .missing}
  | bad {id} : s.resolve q.site = some (some id) → (s.world.role id).constructible = true →
    q.executor.callable = false →
    Construct strict s q {after := s,event := .bad id}
  | abrupt {id err h} : s.resolve q.site = some (some id) → (s.world.role id).constructible = true →
    q.executor.callable = true → s.Read id (.throwValue (.object err),h) →
    Construct strict s q (failAccess s id err h)
  | entered {id h} : s.resolve q.site = some (some id) → (s.world.role id).constructible = true →
    q.executor.callable = true → s.Read id (.normal (.object proto),h) →
    Construct strict s q (enter strict s q.executor id h)

variable {strict : Bool} {s : State} {q : Request} {r : Receipt}

theorem launched {id} (target : s.resolve q.site = some (some id)) :
    construct strict s q = launch strict s q.executor id := by rw [construct,target]

theorem Construct.complete (ok : Construct strict s q r) : construct strict s q = some r := by
  cases ok with
  | missing target => rw [construct,target]
  | bad target yes no => rw [launched target,launch,yes,no]; rfl
  | abrupt target yes valid hit =>
    have get : s.read _ = some _ := Objects.get_iff.mp hit
    rw [launched target,launch,yes,valid,get]
    rfl
  | entered target yes valid hit =>
    have get : s.read _ = some _ := Objects.get_iff.mp hit
    rw [launched target,launch,yes,valid,get]
    rfl

theorem resume_sound {id : ObjectId} {data : Objects.Outcome Unit V}
    (target : s.resolve q.site = some (some id)) (yes : (s.world.role id).constructible = true)
    (valid : q.executor.callable = true) (get : s.read id = some data)
    (ok : resume strict s q.executor id data = some r) : Construct strict s q r := by
  obtain ⟨answer,h⟩ := data
  cases answer with
  | typeError => cases ok
  | throwValue v =>
    cases v with
    | object err =>
      cases ok
      exact .abrupt target yes valid (Objects.get_iff.mpr get)
    | _ => cases ok
  | normal v =>
    cases v with
    | object parent =>
      rw [resume] at ok
      by_cases eq : parent = proto
      · subst parent
        rw [ite_eq_left rfl] at ok
        cases ok
        exact .entered target yes valid (Objects.get_iff.mpr get)
      · rw [ite_eq_right eq] at ok
        cases ok
    | _ => cases ok

theorem construct_iff : construct strict s q = some r ↔ Construct strict s q r := by
  refine ⟨?_,Construct.complete⟩
  intro ok
  unfold construct at ok
  cases target : s.resolve q.site with
  | none => rw [target] at ok; cases ok
  | some opt =>
    cases opt with
    | none =>
      rw [target] at ok
      cases ok
      exact .missing target
    | some id =>
      rw [target] at ok
      change launch strict s q.executor id = some r at ok
      rw [launch] at ok
      cases yes : (s.world.role id).constructible <;> rw [yes] at ok
      · cases ok
      cases valid : q.executor.callable <;> rw [valid] at ok
      · cases ok
        exact .bad target yes valid
      obtain ⟨_,get,more⟩ := Async.bind_some
        (show (s.read id).bind (resume strict s q.executor id) = some r from ok)
      exact resume_sound target yes valid get more

theorem Construct.unique {t : Receipt} (a : Construct strict s q r) (b : Construct strict s q t) :
    r = t := Option.some.inj (a.complete.symm.trans b.complete)

end JsProof.Test262.PromiseBirth
