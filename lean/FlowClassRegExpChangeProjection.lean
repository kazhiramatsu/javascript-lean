import FlowClassRegExpChangeFlags

/-! The checked policy also requires the canonical descriptor layout. In both
    policies the individual property operations execute with their own receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

inductive Policy where
  | observed
  | checked

def Seen : Policy → Machine → ObjectId → Original → Projection → Prop
  | .observed,m,i,q,k => Saw m i q k
  | .checked,m,i,_,k => observes m i k = true

def admissible : Policy → ObjectId → Projection → Plan Unit
  | .observed,_,_ => .done ()
  | .checked,i,k => .read fun m => expectTrue (observes m i k)

theorem admissible_iff {policy i k} :
    Runs machine (admissible policy i k) m () t ↔
      (policy = .checked → observes m i k = true) ∧ t = m := by
  cases policy with
  | observed =>
    exact ⟨fun ran => by cases ran;exact ⟨fun no => (nomatch no),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | checked =>
    rw [admissible,Runs.read_iff,(Confirms.test ..).run]
    exact ⟨fun ⟨a,b⟩ => ⟨fun _ => a,b⟩,fun ⟨a,b⟩ => ⟨a rfl,b⟩⟩

def observe (policy : Policy) (i : ObjectId) (k : Projection) : Plan Parsed :=
  (fetchSlot i).bind fun p => (admissible policy i k).bind fun _ =>
    (storage.embed (view i (original p) k)).bind fun _ => .done p

theorem observe_iff {policy p i k} :
    Runs machine (observe policy i k) m p t ↔
      m.slots i = some p ∧ Seen policy m i (original p) k ∧ t = m := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,slot,rest⟩
    obtain ⟨hit,rfl⟩ := fetch_iff.mp slot
    obtain ⟨_,_,pre,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨layout,rfl⟩ := admissible_iff.mp pre
    obtain ⟨_,_,op,last⟩ := Runs.bind_iff.mp next
    cases last
    obtain ⟨_,ran,rfl⟩ := storage.frame.mp op
    obtain ⟨seen,rfl⟩ := (view_iff hit).mp ran
    refine ⟨hit,?_,rfl⟩
    cases policy with
    | observed => exact seen
    | checked => exact layout rfl
  rintro ⟨hit,seen,eq⟩; subst t
  have facts : (policy = .checked → observes m i k = true) ∧ Saw m i (original p) k := by
    cases policy with
    | observed => exact ⟨fun no => (nomatch no),seen⟩
    | checked => exact ⟨fun _ => seen,saw hit seen⟩
  exact ⟨_,_,fetch_iff.mpr ⟨hit,rfl⟩,.bind (admissible_iff.mpr ⟨facts.1,rfl⟩)
    (.bind (storage.frame.mpr ⟨_,(view_iff hit).mpr ⟨facts.2,rfl⟩,rfl⟩) .done)⟩

theorem seen_again (eq : Same m n) {i k p} (slot : m.slots i = some p)
    (seen : Saw m i (original p) k) : Saw n i (original p) k := by
  have ran := (view_iff slot).mpr ⟨seen,rfl⟩
  rw [eq.heap] at ran
  rw [eq.slot] at slot
  exact ((view_iff slot).mp ran).1

theorem congruent_iff {x y k} :
    congruent x y k = true ↔ ∀ render : Render,
      Projection.value render x k = Projection.value render y k := by
  refine ⟨congruent_sound,fun same => ?_⟩
  cases k with
  | flags => exact decide_eq_true (same (fun _ => []))
  | source | display =>
    apply decide_eq_true
    by_cases eq : x = y
    · exact eq
    have conflict := same (fun z => if z = x then [0] else [1])
    dsimp only [Projection.value] at conflict
    rw [ite_eq_left rfl,ite_eq_right (Ne.symm eq)] at conflict
    cases conflict

/-- A matching own data property suffices for the observational predicate.
    This is a local distinction for arbitrary heaps, not a claim about
    reachability from the profile's fresh realm. -/
def shadow (p : Parsed) : Machine :=
  let o : Object := {properties :=
    [(Strings.Protocol.flags,.data (.primitive (.text (codes (original p)))) true true true)]}
  ⟨⟨[o],{}⟩,fun j => if j = 0 then some p else none⟩

theorem matching_shadow (p : Parsed) :
    Saw (shadow p) 0 (original p) .flags ∧ observes (shadow p) 0 .flags = false ∧
    Runs machine (observe .observed 0 .flags) (shadow p) p (shadow p) ∧
    ¬ ∃ a t, Runs machine (observe .checked 0 .flags) (shadow p) a t := by
  have seen : Saw (shadow p) 0 (original p) .flags := .flags (RegExpFlags.access_iff.mp rfl)
  have miss : observes (shadow p) 0 .flags = false := rfl
  refine ⟨seen,miss,observe_iff.mpr ⟨rfl,seen,rfl⟩,?_⟩
  rintro ⟨_,_,hit⟩
  have wrong : observes (shadow p) 0 .flags = true := (observe_iff.mp hit).2.1
  rw [miss] at wrong;cases wrong

end JsProof.Test262.RegExpRecompile.ChangeFlow
