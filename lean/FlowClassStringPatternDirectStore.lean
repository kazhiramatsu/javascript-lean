import FlowClassStringPatternDirectRows
import FlowLinearIsolate
import FlowClassConfirmIff

/-! The closed fragment projects a Script binding beside the
    intrinsics. Declare, read undefined, assign, and read again in
    the private environment. Return the final environment for
    inspection before projecting back to the unchanged outer heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternDirect.DirectFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternPair.PairFlow (Site immediate immediate_iff observation allocation request
  request_iff request_exact)
open Values (Text Datum)

open RegExpIterator (globalId)
open PrimitiveHome (key)
open TopLevel (Env varProperty)
open Flow.Linear (isolate isolate_iff)

def publish (strict : Bool) (k : Key) (v : V) : Flow.Linear.Code Env Unit :=
  .read fun old => fetch (old.declare (.script strict) k .variable) fun start =>
    .write start <| .read fun live =>
    fetch (live.read (.script strict) k) fun initialValue =>
      Flow.Linear.insist (decide (initialValue = .undef)) <|
        fetch (live.assign (.script strict) k v) fun done =>
          .write done <| .read fun current =>
          fetch (current.read (.script strict) k) fun readBack =>
            expectTrue (decide (readBack = v))

theorem declaration_fresh {o : Object} {strict : Bool} {k : Key} {t : Env}
    (made : (Env.mk o []).declare (.script strict) k .variable = some t) :
    o.own k = none ∧ o.extensible = true := by
  dsimp only [Env.declare,TopLevel.find] at made
  cases own : o.own k with
  | some d => rw [own] at made; cases made
  | none =>
    rw [own] at made
    cases yes : o.extensible with
    | true => exact ⟨rfl,rfl⟩
    | false => rw [yes] at made; cases made

theorem publish_iff {strict k v o finish} :
    Flow.Runs machine (publish strict k v) ⟨o,[]⟩ () finish ↔
      ∃ start : Env, (Env.mk o []).declare (.script strict) k .variable = some start ∧
        start.read (.script strict) k = some .undef ∧
        start.assign (.script strict) k v = some finish ∧
        finish.read (.script strict) k = some v ∧
        finish.target.own k = some (varProperty v) ∧
        ∀ other, other ≠ k → finish.target.own other = o.own other := by
  rw [Flow.Linear.runs_iff,publish,effect]
  constructor
  · intro ok
    cases d : (Env.mk o []).declare (.script strict) k .variable with
    | none => rw [d] at ok; cases ok
    | some start =>
      obtain ⟨absent,free⟩ := declaration_fresh d
      obtain ⟨u,t,declared,first,_,set,last,slot,_,other⟩ :=
        TopLevel.script_shadow (env := ⟨o,[]⟩) rfl absent free strict v
      rw [declared] at ok
      dsimp only [fetch,effect] at ok
      rw [first] at ok
      dsimp only [fetch] at ok
      rw [Flow.Linear.insist,ite_eq_left (decide_eq_true rfl),set] at ok
      dsimp only [fetch,effect] at ok
      rw [last] at ok
      dsimp only [fetch] at ok
      rw [decide_eq_true rfl] at ok
      cases ok
      exact ⟨u,d.symm.trans declared,first,set,last,slot,other⟩
  rintro ⟨start,declared,first,set,last,_⟩
  rw [declared]
  dsimp only [fetch,effect]
  rw [first]
  dsimp only [fetch]
  rw [Flow.Linear.insist,ite_eq_left (decide_eq_true rfl),set]
  dsimp only [fetch,effect]
  rw [last]
  dsimp only [fetch]
  rw [decide_eq_true rfl]
  rfl

def bindGlobal (strict : Bool) (name : String) (v : V) : Code Unit :=
  .read fun h => fetch (h.node globalId) fun o =>
    (isolate (Env.mk o []) (publish strict (key name) v)).bind fun _ => .done ()

theorem bind_effect (strict name v h) :
    Confirms h (bindGlobal strict name v) (available h name) := by
  apply Confirms.of_runs
  intro t
  rw [bindGlobal,Flow.Runs.read_iff]
  cases found : h.node globalId with
  | none =>
    rw [available,found]
    constructor
    · intro run; cases run
    intro no; cases no.1
  | some o =>
    constructor
    · intro run
      obtain ⟨⟨_,out⟩,_,saves,done⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨yes,rfl⟩ := isolate_iff.mp saves
      cases done
      obtain ⟨_,declared,_⟩ := publish_iff.mp yes
      rw [available,found]
      exact ⟨decide_eq_true (declaration_fresh declared),rfl⟩
    rintro ⟨ok,rfl⟩
    obtain ⟨g,node,put⟩ := stored ok v
    rw [found] at node
    cases node
    obtain ⟨start,finish,data⟩ := put strict
    exact .bind (isolate_iff.mpr ⟨publish_iff.mpr ⟨start,data⟩,rfl⟩) .done

theorem stored_iff {h name v} : available h name = true ↔ Stored h name v := by
  refine ⟨fun yes => stored yes v,?_⟩
  rintro ⟨o,found,all⟩
  obtain ⟨_,_,made,_⟩ := all false
  rw [available,found]
  exact decide_eq_true (declaration_fresh made)

end JsProof.Test262.StringPatternDirect.DirectFlow
