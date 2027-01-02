import FlowClassRegExpUndefined

/-! Load mutually distinct object and primitive argument forms.
    A property miss requires the actual lookup to be empty. A
    suppressed method still installs a shadowing own property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCoercion.CoerceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text Datum)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate body body_effect fire fires basic basic_effect)
open StringSplitOrder (Methods)
open StringSplitOrder.OrderFlow (literal literal_iff source source_iff)

open Flow.OrdinaryAccess (unchanged)

def missing (ms : Methods) (name : String) : Code (V × Methods) :=
  (allocate (proto 0)).bind fun i =>
    insist (Realm.scriptIdentifier name) <|
      (Flow.OrdinaryAccess.lookup i (key name) 3).bind fun
        | none => .done (.undef,ms)
        | some _ => .blocked "property found"

theorem missing_iff {ms h name v more u} :
    Runs machine (missing ms name) h (v,more) u ↔ Loaded h ms (.missing name) v u more := by
  rw [missing,Flow.Linear.joined]
  constructor
  · rintro ⟨i,t,found,rest⟩
    have made : h.allocate (proto 0) = (i,t) := Option.some.inj found
    cases accepted : Realm.scriptIdentifier name
    · rw [accepted] at rest
      cases rest
    rw [accepted] at rest
    obtain ⟨(_|d),w,look,last⟩ := Runs.bind_iff.mp rest
    · obtain ⟨empty,rfl⟩ := unchanged.mp look
      cases last
      have fresh := h.allocate_fresh (proto 0)
      rw [made] at fresh
      have miss := Objects.search_iff.mpr empty
      exact .missing accepted made fresh miss ⟨_,miss,read_iff.mpr rfl⟩
    · cases last
  intro hit
  cases hit with
  | missing accepted made _ miss _ =>
    refine ⟨_,_,congrArg some made,?_⟩
    rw [accepted]
    exact .bind (unchanged.mpr ⟨Objects.search_iff.mp miss,rfl⟩) .done

def argument (ms : Methods) : Argument → Code (V × Methods)
  | .absent form => (undefinedPlan form).bind fun _ => .done (.undef,ms)
  | .closed x => source ms x
  | .suppressed xs => literal ms xs mute
  | .missing name => missing ms name
  | .boxed s => (RegExpMatch.AccessFlow.check objectName).bind fun _ =>
      (basic (.boxed (.datum (.text s)))).bind fun v => .done (v,ms)
  | .immediate d => (body (closure d)).bind fun
      | .normal v => .done (v,ms)
      | _ => .blocked "immediate invocation threw"

theorem argument_iff {ms h arg v more u} :
    Runs machine (argument ms arg) h (v,more) u ↔ Loaded h ms arg v u more := by
  constructor
  · intro hit
    cases arg with
    | absent =>
      obtain ⟨_,_,r,last⟩ := Runs.bind_iff.mp hit
      obtain ⟨seen,rfl⟩ := undefined_iff.mp r
      cases last
      exact .absent seen
    | closed => exact .closed (source_iff.mp hit)
    | suppressed =>
      obtain ⟨i,t,alloc,rfl,installed⟩ := literal_iff.mp hit
      have fresh := h.allocate_fresh mute
      rw [alloc] at fresh
      exact .suppressed alloc fresh installed
    | missing => exact missing_iff.mp hit
    | boxed s =>
      obtain ⟨_,_,read,last⟩ := Runs.bind_iff.mp hit
      obtain ⟨found,eq⟩ := (check_effect ..).run.mp read
      rw [eq] at last
      obtain ⟨_,_,make,done⟩ := Flow.Linear.joined.mp last
      rw [basic_effect] at make
      obtain ⟨value,data⟩ := boxed_string h s
      rw [box] at value
      rw [value] at make
      cases make; cases done
      exact .boxed (checked.mp found) value (h.allocate_fresh (proto 13)) data
    | immediate d =>
      obtain ⟨_,_,made,done⟩ := Flow.Linear.joined.mp hit
      rw [body_effect,show StringScripts.invoke (closure d) h =
        some (.normal (.primitive d),h) from rfl] at made
      cases made; cases done
      exact .immediate rfl
  intro got
  cases got with
  | absent seen => exact .bind (undefined_iff.mpr ⟨seen,rfl⟩) .done
  | closed previous => exact source_iff.mpr previous
  | suppressed made _ installed => exact literal_iff.mpr ⟨_,_,made,rfl,installed⟩
  | missing ok made fresh miss found => exact missing_iff.mpr (.missing ok made fresh miss found)
  | boxed r value _ _ =>
    refine .bind ((check_effect ..).run.mpr ⟨checked.mpr r,rfl⟩) (Flow.Linear.joined.mpr ?_)
    rw [box] at value
    exact ⟨_,_,(basic_effect ..).trans value,.done⟩
  | immediate ran => exact Flow.Linear.joined.mpr ⟨_,_,(body_effect ..).trans ran,.done⟩

end JsProof.Test262.RegExpCoercion.CoerceFlow
