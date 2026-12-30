import Test262TemporalZoneTypesRealm

/-!
Exhibit realizable realms for all fourteen call forms. A non-Duration
receiver and a Duration sample have different prototypes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

namespace Example
open TemporalBuiltin.Example (box owner)

def realm (b : Entry) : Realm :=
  ⟨⟨0,1,2,3,fun f => if f = .duration ∧ b.family ≠ .duration then 11 else 4,5,
    fun n => [3,5,7,9,10].contains n⟩,6,7⟩

def root (b : Entry) := (box "Duration" 10).put (key b.family.name) (.data (.object 3) true false true)
def ctor (b : Entry) :=
  if b.proto || b == .constructZoned then owner 4
  else (owner 4).put (key b.name) (.data (.object 5) true false true)
def proto (b : Entry) : Object := if b.proto then box b.name 5 else {prototype := some 1}

def world (b : Entry) : World Unit :=
  ⟨⟨[root b,{}, {prototype := some 1},ctor b,proto b,{},box "constructor" 7,{},
    box "constructor" 9,{},owner 11,{prototype := some 1},{prototype := some 1}],()⟩,
    fun _ => none,0⟩

theorem live (b : Entry) : Live (realm b) ⟨8,9⟩ 12 b (world b) := by
  refine ⟨⟨root b,rfl,Object.own_put _ _ _⟩,⟨ctor b,rfl,?_⟩,?_,rfl,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,by change (9 : Nat) ≠ 7;decide,rfl,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,?_,?_⟩
  · cases b <;> first | (rename_i arg; cases arg) | skip
    all_goals rfl
  · intro ne
    have main : (realm b).prototype b.family = 4 := by
      cases b <;> first | (rename_i arg; cases arg) | skip
      all_goals rfl
    unfold Entry.base
    rw [main]
    cases h : b.proto with
    | true => exact ⟨proto b,rfl,by rw [proto,h];exact Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor b,rfl,?_⟩
      have off : (b == Entry.constructZoned) = false := by
        cases b <;> first | (rename_i arg; cases arg) | skip
        all_goals first | rfl | exact (ne rfl).elim
      rw [ctor,h,off]
      exact Object.own_put _ _ _
  · cases b <;> first | (rename_i arg; cases arg) | skip
    all_goals first
      | exact ⟨3,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩
      | exact ⟨10,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩
  · cases b <;> first | (rename_i arg; cases arg) | skip
    all_goals exact ⟨_,rfl,rfl,rfl⟩

end Example

end JsProof.Test262.TemporalZoneTypes
