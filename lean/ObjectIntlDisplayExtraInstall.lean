import ObjectDefineOwn
import ObjectIntlGetter

/-!
A case-sensitive frame lemma for arbitrary property schedules. Only new, unscheduled keys can receive the adversarial getter. Each getter-only descriptor defaults to non-enumerable and non-configurable under DefineProperty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayExtra
open Properties (Fields Applied define_iff create_iff)

def getter (j : ObjectId) := Descriptor.accessor (some j) none false false
def request (j : ObjectId) : Fields := {getter:=some (some j)}
def add (o : Object) (j : ObjectId) (k : Key) := o.put k (getter j)

def populate : Object → ObjectId → List Key → Object
  | o,_,[] => o
  | o,j,k::ks => populate (add o j k) (j+1) ks

def accepts (schedule : List Key) : Object → ObjectId → List Key → Bool
  | o,_,[] => o.extensible
  | o,j,k::ks => o.extensible && (o.own k).isNone && !(schedule.any fun q => decide (q = k)) &&
      accepts schedule (add o j k) (j+1) ks

inductive Installed : Object → ObjectId → List Key → Object → Prop where
  | nil : Installed o j [] o
  | more : Applied o k (request j) p → p.own k = some (getter j) →
      Installed p (j+1) ks t → Installed o j (k::ks) t

structure Framed (schedule : List Key) (o : Object) (j : ObjectId)
    (ks : List Key) (t : Object) : Prop where
  order : Installed o j ks t
  parent : t.prototype = o.prototype
  preserved : ∀ k ∈ schedule, t.own k = o.own k
  stable : ∀ k d, o.own k = some d → t.own k = some d
  own : ∀ k ∈ ks, ∃ id, t.own k = some (getter id)

theorem separate {k s} (absent : List.any s (fun q : Key => decide (q = k)) = false)
    {name} (mem : name ∈ s) : name ≠ k := by
  intro same
  subst name
  induction mem with
  | head => rw [List.any_cons,decide_eq_true rfl] at absent; cases absent
  | tail _ _ ih =>
    rw [List.any_cons] at absent
    exact ih (Bool.or_eq_false_iff.mp absent).2

theorem framed {s o j ks} (ok : accepts s o j ks = true) :
    Framed s o j ks (populate o j ks) := by
  induction ks generalizing o j with
  | nil => exact ⟨.nil,rfl,fun _ _ => rfl,fun _ _ h => h,(by intro k h;cases h)⟩
  | cons k ks ih =>
    rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Option.isNone_iff_eq_none,Bool.not_eq_true'] at ok
    have step : Applied o k (request j) (add o j k) :=
      define_iff.mp ((create_iff ok.1.1.2).mpr ⟨rfl,ok.1.1.1,rfl⟩)
    have next := ih ok.2
    refine ⟨.more step (Object.own_put ..) next.order,next.parent.trans step.frame.1,
      fun q mem => (next.preserved q mem).trans (step.frame.2.2 q (separate ok.1.2 mem)),?_,?_⟩
    · intro q d atKey
      apply next.stable
      have diff : q ≠ k := by
        intro eq
        rw [eq,ok.1.1.2] at atKey
        cases atKey
      exact (step.frame.2.2 q diff).trans atKey
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨j,next.stable _ _ (Object.own_put ..)⟩
      · exact next.own q later

end JsProof.Objects.Intl.DisplayExtra
