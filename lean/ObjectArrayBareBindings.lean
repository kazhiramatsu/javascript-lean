import ObjectGlobalBindingRules
import ObjectDefineOwn
import ObjectCallSequence
import ObjectArrayBare

/-!
The Script var declarations precede execution of the getter installers.
Inherited names, including toString, get their own global data bindings.
A duplicate var reuses a declared binding. Later assignments preserve
every protected accessor and every unrelated binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayBare
open TopLevel (Env globalWrite varProperty)

def Reserved (o : Object) (k : Key) := ∃ x, o.own k = some (varProperty x)

inductive Hoisted (mode : Bool) : Env → List Key → Env → Prop where
  | done : Hoisted mode env [] env
  | next : env.declare (.script mode) k .variable = some u →
      Hoisted mode u ks t → Hoisted mode env (k::ks) t
  | repeatKey : env.target.own k = some (varProperty .undef) →
      Hoisted mode env ks t → Hoisted mode env (k::ks) t

structure Open (e : Env) : Prop where
  locals : e.locals = []
  grows : e.target.extensible = true
  fresh : ∀ k, e.target.own k = none ∨ e.target.own k = some (varProperty .undef)

variable {mode : Bool} {e : Env} {key : Key}

theorem Open.put (ready : Open e) (k : Key) : Open (globalWrite e k .undef) := by
  refine ⟨ready.locals,ready.grows,?_⟩
  intro other
  by_cases same : other = k
  · subst other; exact .inr (Object.own_put ..)
  · rw [globalWrite,Object.own_put_other _ same]
    exact ready.fresh _

def Initial (o : Object) (k : Key) := o.own k = some (varProperty .undef)

theorem declare (strict : Bool) (ready : Open e) (keys : List Key) :
    ∃ t, Hoisted strict e keys t ∧ Open t ∧ (∀ k ∈ keys, Initial t.target k) ∧
      ∀ k, k ∉ keys → t.target.own k = e.target.own k := by
  induction keys generalizing e with
  | nil => exact ⟨_,.done,ready,fun _ no => (List.not_mem_nil no).elim,fun _ _ => rfl⟩
  | cons k ks ih =>
    have step : ∃ u, Open u ∧ Initial u.target k ∧
        (∀ j, j ≠ k → u.target.own j = e.target.own j) ∧
        (∀ t, Hoisted strict u ks t → Hoisted strict e (k::ks) t) := by
      rcases ready.fresh k with missing | old
      · have localFree : TopLevel.find k e.locals = none := by rw [ready.locals];rfl
        refine ⟨globalWrite e k .undef,ready.put k,Object.own_put ..,
          fun _ ne => Object.own_put_other _ ne _,fun _ tail => ?_⟩
        exact .next (TopLevel.declare_script localFree missing ready.grows strict) tail
      · exact ⟨e,ready,old,fun _ _ => rfl,fun _ tail => .repeatKey old tail⟩
    obtain ⟨u,valid,found,other,extend⟩ := step
    obtain ⟨t,tail,openT,all,rest⟩ := ih valid
    refine ⟨t,extend t tail,openT,?_,?_⟩
    · intro j mem
      by_cases h : j ∈ ks
      · exact all j h
      · have eq := (List.mem_cons.mp mem).resolve_right h
        subst j
        exact (rest _ h).trans found
    · intro j miss
      exact (rest j (fun h => miss (.tail _ h))).trans
        (other j (fun eq => miss (eq ▸ .head _)))

def getter (f : Nat) : Properties.Fields := {getter := some (some f)}
def trap (f : Nat) := Descriptor.accessor (some f) none false false

inductive Installed : Object → Nat → List Key → Object → Prop where
  | done : Installed o f [] o
  | next : Properties.Applied o k (getter f) u →
      Installed u (f+1) ks t → Installed o f (k::ks) t

def Watched (o : Object) (k : Key) := ∃ f, o.own k = some (trap f)

theorem install {o : Object} {ks : List Key} (f : Nat) (grow : o.extensible = true)
    (empty : ∀ k ∈ ks, o.own k = none) (distinct : ks.Nodup) :
    ∃ t, Installed o f ks t ∧ (∀ k ∈ ks, Watched t k) ∧
      ∀ k, k ∉ ks → t.own k = o.own k := by
  induction ks generalizing f o with
  | nil => exact ⟨_,.done,fun _ no => (List.not_mem_nil no).elim,fun _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨unique,tail⟩ := List.nodup_cons.mp distinct
    have absent := empty k (.head _)
    let u := o.put k (trap f)
    have applied : Properties.Applied o k (getter f) u := by
      refine ⟨trap f,?_,?_⟩
      · rw [Properties.Allowed.eq_def,grow,absent]
        exact ⟨rfl,rfl,rfl⟩
      · rw [Properties.install,absent,ite_eq_right (by intro h;cases h)]
    have fresh : ∀ j ∈ ks, u.own j = none := by
      intro j mem
      have ne : j ≠ k := fun eq => unique (eq ▸ mem)
      exact (applied.frame.2.2 j ne).trans (empty _ (.tail _ mem))
    obtain ⟨t,more,watched,frame⟩ := ih (o:=u) (f+1) grow fresh tail
    refine ⟨t,.next applied more,?_,?_⟩
    · intro j mem
      rcases List.mem_cons.mp mem with eq | found
      · subst j;exact ⟨f,(frame _ unique).trans (Object.own_put ..)⟩
      · exact watched j found
    · intro j miss
      exact (frame _ (fun mem => miss (.tail _ mem))).trans
        (applied.frame.2.2 _ (fun eq => miss (eq ▸ .head _)))

end JsProof.Objects.ArrayBare
