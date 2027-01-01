import FlowTypedArrayConversionCopy
import Test262TypedArrayConversionBody

/-! A callback makes each assertion immediately after the corresponding
action. Shared-buffer copies pair one assertion with each ordered pair
of backing stores. Early returns bypass both mutation and observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}
open Flow.Linear (isolate isolate_iff)
variable {c : Claim} {cs : List Claim} {plan : Code Bytes Datum}
  {p : TypedArrayConversion.Program} {pairs : List (Bool × Bool)}

def observe (y : Datum) (plan : Code Bytes Datum) (c : Claim) : Code Unit Unit :=
  (isolate zeros plan).bind fun actual =>
    require (actual.1 = y) <| require (asserted actual.1 c = true) (.done ())

theorem observe_iff :
    Runs machine (observe y plan c) () () () ↔
      (∃ last, Runs machine plan zeros y last) ∧ asserted y c = true := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,⟨⟩,act,check⟩
    obtain ⟨e,next⟩ := require_iff.mp check
    dsimp only at e
    cases e
    exact ⟨⟨_,(isolate_iff.mp act).1⟩,(require_iff.mp next).1⟩
  · rintro ⟨⟨_,ran⟩,good⟩
    exact ⟨(y,_),(),isolate_iff.mpr ⟨ran,rfl⟩,require_iff.mpr
      ⟨rfl,require_iff.mpr ⟨good,.done⟩⟩⟩

def shared (le : Bool) (f : Field) (x y : Datum) :
    List (Bool × Bool) → List Claim → Code Unit Unit
  | [],[] => .done ()
  | (a,b)::rest,c::cs =>
    let src := fresh .int32 a
    (observe y (transfer src (successor src f b) le x y) c).bind fun _ =>
      shared le f x y rest cs
  | _,_ => .blocked "incorrect assertion count"

theorem shared_iff (count : cs.length = pairs.length) :
    Runs machine (shared le f x y pairs cs) () () () ↔
      Pairs le f x y pairs ∧ cs.all (asserted y) = true := by
  induction pairs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨fun _ => ⟨.nil,rfl⟩,fun _ => .done⟩
    | cons => cases count
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    cases cs with
    | nil => cases count
    | cons claim tail =>
      rw [shared,Runs.bind_iff,List.all_cons,Bool.and_eq_true]
      constructor
      · rintro ⟨⟨⟩,⟨⟩,act,next⟩
        obtain ⟨write,ok⟩ := observe_iff.mp act
        obtain ⟨pairs,complete⟩ := (ih (Nat.succ.inj count)).mp next
        exact ⟨.next (transfer_iff.mp write) pairs,ok,complete⟩
      · rintro ⟨ps,ok,good⟩
        cases ps with
        | next put others =>
          exact ⟨(),(),observe_iff.mpr ⟨transfer_iff.mpr put,ok⟩,
            (ih (Nat.succ.inj count)).mpr ⟨others,good⟩⟩

def act (le : Bool) (f : Field) (x y : Datum) (action : Action) (claims : List Claim) :
    Code Unit Unit :=
  match action,claims with
  | .construct,[c] => observe y (init (fresh f) le x) c
  | .replace how,[c] => observe y (replace (fresh f) le x y how) c
  | .map,[c] => observe y (mapOne (fresh f) le x y) c
  | .copy,[c] =>
    let src := fresh .float64
    observe y (transfer src (successor src f) le x y) c
  | .shared,cs => shared le f x y [(true,false),(false,true),(true,true)] cs
  | _,_ => .blocked "incorrect assertion count"

theorem single {action : Action} (one : action.count = 1) (active : action.active f = true) :
    Runs machine (act le f x y action [c]) () () () ↔
      Performed le f x y action ∧ asserted y c = true := by
  cases action with
  | construct =>
    rw [act,observe_iff]
    constructor
    · exact fun ⟨⟨_,h⟩,a⟩ => ⟨.construct (initialized h),a⟩
    · rintro ⟨done,a⟩
      cases done with
      | skipped no => cases no
      | construct ok =>
        obtain ⟨_,run,_⟩ := realize_init ok (identical _)
        exact ⟨⟨_,run⟩,a⟩
  | replace how =>
    rw [act,observe_iff,replace_iff]
    constructor
    · exact fun ⟨⟨_,_,h,k⟩,a⟩ => ⟨.replace h k,a⟩
    · rintro ⟨done,a⟩
      cases done with
      | skipped no => cases no
      | replace h k => exact ⟨⟨_,_,h,k⟩,a⟩
  | map =>
    rw [act,observe_iff,map_iff]
    constructor
    · exact fun ⟨h,a⟩ => ⟨.map h,a⟩
    · rintro ⟨done,a⟩
      cases done with
      | skipped no => cases no
      | map h => exact ⟨h,a⟩
  | copy =>
    rw [act]
    dsimp only
    rw [observe_iff,transfer_iff]
    constructor
    · exact fun ⟨h,a⟩ => ⟨.copy h,a⟩
    · rintro ⟨done,a⟩
      cases done with
      | skipped no => cases no.symm.trans active
      | copy h => exact ⟨h,a⟩
  | shared => cases one

def guarded (p : TypedArrayConversion.Program) (le : Bool) (f : Field) (x y : Datum) :
    Code Unit Unit :=
  if p.action.active f then act le f x y p.action p.claims else .done ()

theorem guarded_iff (count : p.claims.length = p.action.count) :
    Runs machine (guarded p le f x y) () () () ↔
      Performed le f x y p.action ∧ (p.action.active f = true → p.claims.all (asserted y) = true) := by
  rw [guarded]
  cases active : p.action.active f with
  | false => exact ⟨fun _ => ⟨.skipped active,fun no => by cases no⟩,fun _ => .done⟩
  | true =>
    rw [ite_eq_left rfl]
    by_cases one : p.action.count = 1
    · obtain ⟨claim,eq⟩ := List.length_eq_one_iff.mp (count.trans one)
      rw [eq,single one active,List.all_cons,List.all_nil,Bool.and_true]
      exact ⟨fun ⟨ok,a⟩ => ⟨ok,fun _ => a⟩,fun ⟨ok,a⟩ => ⟨ok,a rfl⟩⟩
    · have eq : p.action = .shared := by
        cases ha : p.action <;> rw [ha] at one <;> first | rfl | exact False.elim (one rfl)
      rw [eq] at count
      rw [eq,act,shared_iff count]
      constructor
      · exact fun ⟨ok,a⟩ => ⟨.shared ok,fun _ => a⟩
      · rintro ⟨done,a⟩
        cases done with
        | skipped no => rw [eq] at active; cases no.symm.trans active
        | shared good => exact ⟨good,a rfl⟩

end JsProof.Test262.TypedArrayConversionComposition
