import Test262RegExpDetachedVisit

/-! The alias is an environment reference in the assertion callback.
A bare call supplies undefined even in a sloppy Script. The installed
getters are still present when that call occurs. Compare the thrown
constructor identity with the actual harness argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDetached
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Resolved resolve resolved)
open RegExpToString (Executed)

def installed (h : World) (s : Text) :=
  match (h.node globalId).bind (·.own (.string s)) with
  | some (.accessor (some i) none false false) => (h.node i).isSome
  | _ => false

theorem installed_getter (ok : installed h s = true) :
    ∃ id, present h s id ∧ (h.node id).isSome = true := by
  unfold installed at ok
  split at ok
  next i found => exact ⟨i,found,ok⟩
  next => cases ok

theorem global_throw {ops : RegExpUnit.Ops S} {h t : Heap S} {o : Object}
    (node : h.node globalId = some o)
    (found : o.own RegExpConstructor.sourceKey = some (accessor fn))
    (fuel : ops.fuel = n+1) (thrown : ops.getter fn global [] h = (.throwValue e,t)) :
    Executed ops h global (.throwValue e,t) := by
  apply RegExpToString.source_throw
  rw [fuel]
  exact ⟨_,.own node found,read_iff.mpr thrown⟩

def run (p : Program) : Option World := do
  let h ← GlobalVar.introduce globalId initial (key p.alias)
  let u ← visit p.fields h
  if resolve u method then
    let t ← GlobalVar.place globalId u (key p.alias) (.object methodId)
    if (expected p.typeError).check t && resolve t p.target.path && p.fields.all (installed t) then
      return t
    else none
  else none

structure Ran (p : Program) (t : World) : Prop where
  setup : ∃ h i f u, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.alias) h) ∧
    Visited p.fields h i f u ∧ Resolved u method ∧
    ∀ strict, GlobalVar.Placed globalId getter strict u (key p.alias) (.object methodId) t
  argument : (expected p.typeError).Read t
  binding : ∀ strict, ∃ o, t.node globalId = some o ∧
    GlobalVar.bare (GlobalVar.env o) (key p.alias) strict = some (.object methodId,.undef)
  method : Resolved t p.target.path
  guards : ∀ x ∈ p.fields, ∃ id, present t x id ∧ (t.node id).isSome = true
  abrupt : ∀ ops, Executed ops t (.primitive p.target.arg) (.typeError,t)

theorem all_guards {xs : List Text} (ok : xs.all (installed t) = true) :
    ∀ x ∈ xs, ∃ id, present t x id ∧ (t.node id).isSome = true := by
  induction xs with
  | nil => intro _ miss;cases miss
  | cons s xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x hit
    cases hit with
    | head => exact installed_getter head
    | tail _ found => exact ih tail x found

theorem ran (ok : run p = some t) : Ran p t := by
  obtain ⟨h,intro,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,entered,after⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,f,visits⟩ := visited entered
  split at after
  next path =>
    obtain ⟨z,assigned,done⟩ := Assign.bind_some_iff.mp after
    split at done
    next success =>
      cases done
      obtain ⟨reads,guards⟩ := Bool.and_eq_true_iff.mp success
      obtain ⟨error,call⟩ := Bool.and_eq_true_iff.mp reads
      have write := GlobalVar.placed getter assigned
      exact ⟨⟨h,i,f,u,GlobalVar.introduced intro,visits,resolved path,write⟩,
        RegExpMatch.Lookup.read error,fun strict => (write strict).detached,
        resolved call,all_guards guards,fun ops => RegExpToString.primitive ops _ _⟩
    next => cases done
  next => cases after

def check (p : Program) :=
  (run p).isSome && decide ((expected p.typeError).value = .object typeId)

def Verified (p : Program) :=
  ∃ t, Ran p t ∧ (expected p.typeError).value = .object typeId

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨yes,matchId⟩ := Bool.and_eq_true_iff.mp ok
  cases outcome : run p with
  | none => rw [outcome] at yes;cases yes
  | some t => exact ⟨t,ran outcome,of_decide_eq_true matchId⟩

theorem disagreement (ok : run p = some t)
    (wrong : (expected p.typeError).value ≠ .object typeId) :
    Ran p t ∧ check p = false ∧ ¬ Verified p := by
  exact ⟨ran ok,by rw [check,decide_eq_false wrong,Bool.and_false],
    fun ⟨_,_,same⟩ => wrong same⟩

end JsProof.Test262.RegExpDetached
