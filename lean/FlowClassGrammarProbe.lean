import FlowClassPropertyProbe
import Test262ClassGrammarVerify

/-!
A method descriptor goes through the shared property helper's data path.
An accessor has no writability trial. Its visibility and configurability
are checked before deletion, and the next command sees the resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t : Store} {i : ObjectId} {name : String} {key : Text} {w : Bool}

def method (i : ObjectId) (key : Text) : ProgramStep Unit :=
  fetch (fun h => h.node i) fun o =>
  choose (o.own (.string key)) fun
    | .data old true false true =>
      choose (WithProperties.trial old) (PropertyFlow.exercise i (.string key))
    | _ => .blocked "expected a writable non-enumerable method"

theorem method_iff :
    Runs machine (method i key) h () t ↔ Probe h i key true t := by
  rw [method,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨o,node,run⟩
    obtain ⟨desc,found,rest⟩ := choose_iff.mp run
    split at rest
    · obtain ⟨v,trial,ran⟩ := choose_iff.mp rest
      have matchEnd := (PropertyFlow.exercise_iff
        (WithProperties.trip_probe PropertyFlow.hostile node found v)).mp ran
      cases matchEnd
      exact .method trial (fun f => WithProperties.trip_probe f node found v)
    · cases rest
  · intro ok
    cases ok with
    | method trial probes =>
      obtain ⟨o,_,_,_,node,found,_⟩ := probes PropertyFlow.hostile
      exact ⟨o,node,choose_iff.mpr ⟨_,found,choose_iff.mpr ⟨_,trial,
        (PropertyFlow.exercise_iff (probes PropertyFlow.hostile)).mpr rfl⟩⟩⟩

def remove (i : ObjectId) (key : Text) : ProgramStep Unit :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift (fun h => Properties.delete h i (.string key)))
    fun deleted =>
      (Flow.ObjectEffect.require deleted : ProgramStep Unit).bind fun _ =>
        fetch (fun h => h.node i) fun o =>
          Flow.ObjectEffect.require (o.own (.string key)).isNone

theorem remove_iff :
    Runs machine (remove i key) h () t ↔
      Properties.delete h i (.string key) = some (.normal true,t) ∧
      ∃ o, t.node i = some o ∧ o.own (.string key) = none := by
  rw [remove,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨ok,_,del,tail⟩
    obtain ⟨⟨⟩,_,result,run⟩ := Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := Flow.ObjectEffect.require_iff.mp result
    rw [fetch,Runs.read_iff,choose_iff] at run
    obtain ⟨o,node,check⟩ := run
    obtain ⟨gone,rfl⟩ := Flow.ObjectEffect.require_iff.mp check
    exact ⟨Runs.action_iff.mp del,o,node,Option.isNone_iff_eq_none.mp gone⟩
  · rintro ⟨del,o,node,gone⟩
    exact ⟨true,_,Runs.action_iff.mpr del,Runs.bind_iff.mpr
      ⟨(),_,Flow.ObjectEffect.require_iff.mpr ⟨rfl,rfl⟩,.read (choose_iff.mpr
        ⟨_,node,Flow.ObjectEffect.require_iff.mpr ⟨Option.isNone_iff_eq_none.mpr gone,rfl⟩⟩)⟩⟩

def accessorProbe (i : ObjectId) (key : Text) : ProgramStep Unit :=
  fetch (fun h => h.node i) fun o =>
  choose (o.own (.string key)) fun
    | .accessor _ _ false true => remove i key
    | _ => .blocked "expected a configurable non-enumerable accessor"

theorem accessor_probe :
    Runs machine (accessorProbe i key) h () t ↔ Probe h i key false t := by
  rw [accessorProbe,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨o,node,run⟩
    obtain ⟨desc,found,rest⟩ := choose_iff.mp run
    split at rest
    · obtain ⟨delete,_,post,gone⟩ := remove_iff.mp rest
      exact .accessor node found (accessor_hidden node found) delete post gone
    · cases rest
  · intro ok
    cases ok with
    | accessor node found _ delete post gone =>
      exact ⟨_,node,choose_iff.mpr ⟨_,found,remove_iff.mpr ⟨delete,_,post,gone⟩⟩⟩

def verify (name : String) (key : Text) (w : Bool) : ProgramStep Unit :=
  fetch (fun h => lookup name h.extra.classes) fun c =>
    if w then method c.proto key else accessorProbe c.proto key

theorem verify_iff :
    Runs machine (verify name key w) h () t ↔ Verified h name key w t := by
  rw [verify,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨c,cls,run⟩
    refine ⟨_,cls,?_⟩
    cases w
    · exact accessor_probe.mp run
    · exact method_iff.mp run
  · rintro ⟨c,cls,ok⟩
    refine ⟨_,cls,?_⟩
    cases w
    · exact accessor_probe.mpr ok
    · exact method_iff.mpr ok

theorem deleted (ok : Runs machine (verify name key w) h () t) :
    ∃ c o, lookup name h.extra.classes = some c ∧
      t.node c.proto = some o ∧ o.own (.string key) = none := by
  obtain ⟨c,installed,probe⟩ := verify_iff.mp ok
  obtain ⟨o,node,gone⟩ := probe.deleted
  exact ⟨_,_,installed,node,gone⟩

end JsProof.Test262.Classes.GrammarFlow
