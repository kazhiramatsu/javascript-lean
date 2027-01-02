import FlowClassRegExpChangeStart

/-! An inline argument allocates a distinct new pattern. A self reference
    instead repeats binding lookup without changing receiver identity. -/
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

def read (q : RegExpMatch.Lookup) : Plan Unit :=
  storage.embed (RegExpMatch.AccessFlow.check q)

theorem read_iff {q} :
    Runs machine (read q) m () t ↔ q.Read m.heap ∧ t = m := by
  rw [read,storage.frame]
  constructor
  · rintro ⟨_,got,rfl⟩
    obtain ⟨seen,rfl⟩ := (check_effect ..).run.mp got
    exact ⟨checked.mp seen,rfl⟩
  rintro ⟨seen,rfl⟩
  exact ⟨_,(check_effect ..).run.mpr ⟨checked.mpr seen,rfl⟩,rfl⟩

def before (qs : List RegExpMatch.Lookup) (name : String) (i : ObjectId) : Plan Unit :=
  (storage.embed (path qs)).bind fun _ => read (RegExpBirth.lookup name i)

theorem before_iff {qs name i} :
    Runs machine (before qs name i) m () t ↔
    (RegExpMatch.Resolved m.heap qs ∧ (RegExpBirth.lookup name i).Read m.heap) ∧ t = m := by
  rw [before,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨_,hit,rfl⟩ := storage.frame.mp first
    obtain ⟨seen,rfl⟩ := (path_effect ..).run.mp hit
    obtain ⟨found,rfl⟩ := read_iff.mp last
    exact ⟨⟨resolves.mp seen,found⟩,rfl⟩
  rintro ⟨⟨a,b⟩,rfl⟩
  exact ⟨(),_,storage.frame.mpr ⟨_,(path_effect ..).run.mpr ⟨resolves.mpr a,rfl⟩,rfl⟩,
    read_iff.mpr ⟨b,rfl⟩⟩

def argumentPlan (name : String) (i : ObjectId) : Pattern → Plan V
  | .text s => .done (.primitive (.text s))
  | .absent => .done .undef
  | .literal x => (build false x).bind fun j => .done (.object j)
  | .self => (read (RegExpBirth.lookup name i)).bind fun _ => .done (.object i)

theorem argument_iff {name i p v} :
    Runs machine (argumentPlan name i p) m v t ↔ argument m name i p = some (v,t) := by
  cases p with
  | text | absent => exact Flow.Effect.Implements.done _
  | literal =>
    rw [argumentPlan,Runs.bind_iff,argument,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,_,made,done⟩
      cases done; exact ⟨_,build_iff.mp made,rfl⟩
    rintro ⟨⟨_,_⟩,made,done⟩
    cases done; exact ⟨_,_,build_iff.mpr made,.done⟩
  | self =>
    rw [argumentPlan,Runs.bind_iff,argument]
    constructor
    · rintro ⟨_,_,ran,last⟩
      obtain ⟨hit,rfl⟩ := read_iff.mp ran
      cases last; exact ite_eq_left (checked.mpr hit)
    intro ok
    cases evaluated (p := .self) (name := name) (m := m) (i := i) ok with
    | self hit => exact ⟨_,_,read_iff.mpr ⟨hit,rfl⟩,.done⟩

theorem argument_again (eq : Same m n) {name i p v} (seen : Argument m name i p v t) :
    ∃ u, Runs machine (argumentPlan name i p) n v u ∧ Same t u := by
  cases seen with
  | text | absent => exact ⟨n,.done,eq⟩
  | literal first =>
    obtain ⟨u,ran,last⟩ := build_again eq first
    exact ⟨u,.bind ran .done,last⟩
  | self hit =>
    rw [eq.heap] at hit
    exact ⟨n,.bind (read_iff.mpr ⟨hit,rfl⟩) .done,eq⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
