import Test262RegExpRelationStart

/-! A successful invocation either reuses the original identity or
recompiles the resolved internal source and flags on a fresh receiver.
The dispatch result, including its heap, determines this choice.
No public source getter or engine-specific source spelling is used. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRelation
open Objects
open StringFlags (Realm original)
open RegExpDispatch (Choice text)
open RegExpModifier (Source ctorName createRx entered Entered)

def clone (s : Source) : Source := ⟨⟨s.x.pattern,some s.x.code⟩,false⟩

def finish (f : Form) (i : ObjectId) (t : Realm) : Choice → Option (ObjectId × Realm)
  | .reuse j => some (j,t)
  | .prepare p flags => do
    let .branded s := f | none
    if p = text s.x.pattern ∧ flags = text s.x.code then
      let (_,j,u) ← createRx t (clone s)
      if i ≠ j then some (j,u) else none
    else none

inductive Finished : Form → ObjectId → Realm → Choice → ObjectId → Realm → Prop where
  | reused : Finished f i t (.reuse i) i t
  | fresh : Entered t (clone s) q j u → i ≠ j → original u.scope i = original t.scope i →
      Finished (.branded s) i t (.prepare (text s.x.pattern) (text s.x.code)) j u

def dispatch (f : Form) (i : ObjectId) (r : Realm) :=
  RegExpDispatch.run (f.ops r.scope i) (original r.scope) .call r.heap i .undef

def Dispatched (f : Form) (i : ObjectId) (r : Realm) (a : Choice) (h : StringScripts.World) :=
  RegExpDispatch.Ran (f.ops r.scope i) (original r.scope) .call r.heap i .undef (.normal a,h)

theorem finished {r : Realm} (seen : Dispatched f i r a h)
    (ok : finish f i {r with heap := h} a = some (j,u)) :
    Finished f i {r with heap := h} a j u := by
  cases a with
  | reuse k =>
    cases ok
    cases (RegExpDispatch.reuse_iff.mp seen).2.2.1
    exact .reused
  | prepare p flags =>
    cases f with
    | plain => cases ok
    | branded s =>
      rw [finish] at ok
      dsimp only at ok
      split at ok
      next values =>
        obtain ⟨rfl,rfl⟩ := values
        obtain ⟨⟨q,k,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
        dsimp only at done
        split at done
        next apart =>
          cases done
          exact .fresh (entered hit) apart (RegExpCopy.previous hit apart)
        next => cases done
      next => cases ok

theorem Finished.old (ok : Finished f i t a j u) : original u.scope i = original t.scope i := by
  cases ok with
  | reused => rfl
  | fresh _ _ unchanged => exact unchanged

theorem Finished.same (ok : Finished f i t a j u) : i = j ↔ a = .reuse i := by
  cases ok with
  | reused => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | fresh _ apart _ => exact ⟨fun eq => False.elim (apart eq),fun eq => by cases eq⟩

def invoke (f : Form) (i : ObjectId) (r : Realm) : Option (ObjectId × Realm) := do
  if ctorName.check r.heap then
    let (.normal a,h) ← dispatch f i r | none
    finish f i {r with heap := h} a
  else none

structure Invoked (f : Form) (i : ObjectId) (r : Realm) (j : ObjectId) (u : Realm) : Prop where
  name : ctorName.Read r.heap
  brand : Branded f i r
  steps : ∃ a h, Dispatched f i r a h ∧ Finished f i {r with heap := h} a j u
  retains : Branded f i u
  identity : i = j ↔ ∃ h, Dispatched f i r (.reuse i) h

theorem invoked (brand : Branded f i r) (ok : invoke f i r = some (j,u)) :
    Invoked f i r j u := by
  unfold invoke at ok
  split at ok
  next found =>
    obtain ⟨⟨result,h⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal a =>
      have seen : Dispatched f i r a h := RegExpDispatch.run_iff.mp ran
      have last := finished seen done
      refine ⟨RegExpMatch.Lookup.read found,brand,⟨a,h,seen,last⟩,last.old.trans brand,?_⟩
      rw [last.same]
      constructor
      · intro eq;subst a;exact ⟨h,seen⟩
      · rintro ⟨_,early⟩
        exact Objects.Completion.normal.inj (Prod.mk.inj (RegExpDispatch.unique seen early)).1
    | _ => cases done
  next => cases ok

theorem Invoked.reads (ok : Invoked f i r j u) :
    let ops := f.ops r.scope i
    i = j ↔ ∃ t, ops.strings.isRegExp r.heap (.object i) = some (.normal true,t) ∧
      Get ops.getter t i SpeciesConstructor.ctorKey (.object i) ops.fuel
        (.normal (.object ops.ctor),u.heap) := by
  constructor
  · intro eq
    obtain ⟨a,h,seen,last⟩ := ok.steps
    have path := last.same.mp eq
    subst a
    cases last
    exact (RegExpDispatch.reuse_iff.mp seen).2.2.2
  · rintro ⟨t,yes,got⟩
    exact ok.identity.mpr ⟨u.heap,RegExpDispatch.identity yes got _⟩

end JsProof.Test262.RegExpRelation
