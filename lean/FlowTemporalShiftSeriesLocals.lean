import FlowTemporalShiftSeriesInvoke

/-!
Make the final locals obligation executable. Repeated names must consult
the nearest binding in the entire environment. A reserved name with no
payload hides every earlier entry of the same name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

variable {names more : List String}

def checkName (m : Host) (e : Env) (loc : Locations) (name : String) : Code S Unit :=
  match TemporalDurationString.lookup e name with
  | none => .done ()
  | some x => stored m.base (loc name) x

def Available (m : Host) (w : World S) (e : Env) (loc : Locations) (name : String) :=
  ∀ x, TemporalDurationString.lookup e name = some x → Stored m.base w (loc name) x

theorem name_iff : Flow.Runs sys (checkName m e loc name) w () t ↔
    Available m w e loc name ∧ w = t := by
  rw [checkName]
  cases hit : TemporalDurationString.lookup e name with
  | none =>
    rw [Flow.Runs.done_iff,and_iff_right rfl]
    exact (and_iff_right (fun _ eq => (by rw [hit] at eq;cases eq))).symm
  | some x =>
    rw [stored_iff]
    refine and_congr_left' ⟨?_,fun h => h _ hit⟩
    intro obj y eq
    cases Option.some.inj (eq.symm.trans hit)
    exact obj

def checkNames (m : Host) (e : Env) (loc : Locations) (names : List String) : Code S Unit :=
  Flow.Series.compile (checkName m e loc) names

theorem names_iff : Flow.Runs sys (checkNames m e loc names) w () t ↔
    (∀ n ∈ names, Available m w e loc n) ∧ w = t := by
  induction names with
  | nil =>
    rw [checkNames,Flow.Series.empty]
    exact (and_iff_right (fun _ h => by cases h)).symm
  | cons name tail ih =>
    rw [checkNames,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,rest⟩
      obtain ⟨head,rfl⟩ := name_iff.mp one
      obtain ⟨other,same⟩ := ih.mp rest
      refine ⟨?_,same⟩
      intro n hit
      cases hit with
      | head => exact head
      | tail _ h => exact other n h
    · rintro ⟨all,rfl⟩
      exact ⟨_,name_iff.mpr ⟨all _ (.head _),rfl⟩,ih.mpr ⟨fun n h => all n (.tail _ h),rfl⟩⟩

theorem lookup_listed (hit : TemporalDurationString.lookup e name = some x) :
    name ∈ e.map Prod.fst := by
  induction e with
  | nil => cases hit
  | cons pair tail ih =>
    rcases pair with ⟨n,v⟩
    rw [TemporalDurationString.lookup] at hit
    by_cases eq : name = n
    · subst name;exact .head _
    rw [ite_eq_right eq] at hit
    exact .tail _ (ih hit)

def close (m : Host) (e : Env) (loc : Locations) : Code S Unit :=
  checkNames m e loc (e.map Prod.fst)

theorem close_iff :
    Flow.Runs sys (close m e loc) w () t ↔ Locals m w e loc ∧ w = t := by
  rw [close,names_iff]
  exact and_congr_left' ⟨fun all n x hit => all n (lookup_listed hit) x hit,
    fun all n _ => all n⟩

end JsProof.Test262.TemporalShiftSeriesComposition
