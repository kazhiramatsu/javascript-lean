import Test262DateTable

/-!
A witness realm with the 18 date getters and 15 setters on one
prototype. The unoccupied indices correspond to the two absent weekday
setters. Neither address is callable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTable.Example
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

def rank : Field → Nat
  | .date => 0
  | .day => 1
  | .fullYear => 2
  | .hours => 3
  | .milliseconds => 4
  | .minutes => 5
  | .month => 6
  | .seconds => 7

def function : Method → ObjectId
  | .getTime => 2
  | .setTime => 9
  | .offset => 10
  | .get false f => 11 + rank f
  | .get true f => 19 + rank f
  | .set false f => 27 + rank f
  | .set true f => 35 + rank f

def fields : List Field :=
  [.date,.day,.fullYear,.hours,.milliseconds,.minutes,.month,.seconds]

def setters : List Field := [.date,.fullYear,.hours,.milliseconds,.minutes,.month,.seconds]

def all : List Method :=
  [.getTime,.setTime,.offset] ++ fields.map (.get false) ++ fields.map (.get true) ++
    setters.map (.set false) ++ setters.map (.set true)

def methods : Object :=
  {properties := all.map fun m => (key m.name,.data (.object (function m)) true false true)}

def table : Table := ⟨{ DateRealm.Example.realm with
  calls := fun i => DateRealm.Example.realm.calls i || (decide (9 ≤ i) && decide (i < 43) &&
    i != 28 && i != 36) },function⟩

def world (s : S) : World S :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,methods,{prototype := some 3},
    DateRealm.Example.box "call" 4,{},DateRealm.Example.box "constructor" 6,{}, {},{}] ++
      List.replicate 34 {prototype := some 3},s⟩,fun _ => none⟩

theorem entry (m : Method) (listed : m.listed = true) :
    methods.own (key m.name) = some (.data (.object (function m)) true false true) := by
  cases m with
  | get u f | set u f => cases u <;> cases f <;> first | rfl | cases listed
  | _ => rfl

theorem call (m : Method) (listed : m.listed = true) :
    table.realm.calls (function m) = true := by
  cases m with
  | get u f | set u f => cases u <;> cases f <;> first | rfl | cases listed
  | _ => rfl

theorem ready (s : S) : Ready table (world s) := by
  exact ⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨methods,rfl,entry .getTime rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,fun m h => ⟨methods,rfl,entry m h⟩,call⟩

end JsProof.Test262.DateTable.Example
