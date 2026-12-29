import Test262JSONTrap

/-! Three transparent proxies share one realm. The first targets
a record with an explicit length property, the second targets an
array with a named property, and the third forwards to that array
proxy. Each operation retains the original receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONVisibility
open Objects
open Values (Text)
open GeneratorMeta (Store V)
open JSONTrap (Log State blank)

abbrev arrayId : ObjectId := 3

inductive Target where
  | record | array | nested
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.id : Target → ObjectId
  | .record => 5
  | .array => 7
  | .nested => 9

structure Step where
  target : Target
  slot : Nat
  input : Text
  expected : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  field : Text
  recordLength : JSONDirect.Literal
  recordValue : JSONDirect.Literal
  arrayValue : JSONDirect.Literal
  steps : List Step
  deriving Repr, Lean.ToExpr

def hooks : Proxies.Hooks Log :=
  { Proxies.inert with
    link := fun _ i => match i with
      | 5 => .live 2 4
      | 7 => .live arrayId 6
      | 9 => .live 7 8
      | _ => .ordinary
    lookup := fun h i method => JSONTrap.select h i (JSONTrap.method method) }

def isArray (source : Store) (s : State) (i : ObjectId) :=
  Proxies.Chain.isArray hooks (JSONReviver.arrayTag source) s 4 i

theorem forward_array (source : Store) (h : State) :
    isArray source h Target.array.id = JSONReviver.arrayTag source h arrayId ∧
    isArray source h Target.nested.id = JSONReviver.arrayTag source h arrayId := ⟨rfl,rfl⟩

theorem forward_record (source : Store) (h : State) :
    isArray source h Target.record.id = JSONReviver.arrayTag source h 2 := rfl

theorem length_receiver {h : State}
    (outer : hooks.lookup h 8 .read = (.normal none,h))
    (inner : hooks.lookup h 6 .read = (.normal none,h)) :
    JSONTrap.get hooks h Target.nested.id Assign.lengthKey =
      Objects.get JSONReviver.noGetters h arrayId Assign.lengthKey (.object 9) h.nodes.length :=
  Proxies.Chain.nested (depth:=1) (target:=7) (handler:=8) (other:=arrayId)
    (otherHandler:=6) rfl outer rfl inner rfl

def setup (field : Text) (length value : Values.Datum) : State :=
  let recTarget := (blank.put Assign.lengthKey (.fresh (.primitive length))).put
    (.string field) (.fresh (.primitive value))
  ⟨ModuleJSON.Data.initial.nodes ++ [recTarget,ModuleJSON.Data.Shape.array.base,
    blank,blank,blank,blank,blank,blank],{}⟩

def init (p : Program) : Option Store := do
  let length ← p.recordLength.eval
  let value ← p.recordValue.eval
  let item ← p.arrayValue.eval
  let first := setup p.field length value
  let (.normal true,s) ← Proxies.set hooks JSONReviver.noGetters first Target.array.id
    (.string p.field) (.primitive item) (.object Target.array.id) | none
  return ⟨s.nodes,()⟩

def Ready (p : Program) (live : Store) :=
  ∃ length value item s,
    p.recordLength.eval = some length ∧ p.recordValue.eval = some value ∧
    p.arrayValue.eval = some item ∧
    Proxies.set hooks JSONReviver.noGetters (setup p.field length value) Target.array.id
      (.string p.field) (.primitive item) (.object Target.array.id) = some (.normal true,s) ∧
    live.nodes = s.nodes

theorem ready {p live} (ok : init p = some live) : Ready p live := by
  unfold init at ok
  obtain ⟨length,l,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨value,v,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨item,d,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨done,s⟩,set,ok⟩ := Assign.bind_some_iff.mp ok
  cases done with
  | typeError | throwValue => cases ok
  | normal b =>
    cases b <;> cases ok
    exact ⟨length,value,item,s,l,v,d,set,rfl⟩

def callback (step : Step) (s : State) (i : ObjectId) (k : Text) (v : V) :
    Option (Outcome Log V) := do
  let t ← JSONTrap.put hooks s i step.slot (.object step.target.id)
  return (.normal v,{t with extra := {t.extra with
    returns := (i,k) :: t.extra.returns, writes := i :: t.extra.writes}})

def create (source : Store) (s : State) (i : ObjectId) (k : Text) (v : V) :=
  Proxies.dispatch hooks .define (fun h j => JSONReviver.data source h j k v)
    (fun _ _ _ _ => none) s i

def world (step : Step) (source : Store) : Reviver.Ops Log where
  get s i k := JSONTrap.get hooks s i (.string k)
  isArray := isArray source
  length s i := Reviver.thenDo (JSONTrap.get hooks s i Assign.lengthKey) JSONTrap.exactLength
  keys := JSONTrap.names hooks
  remove _ _ _ := none
  createData := create source
  call s i k v _ := callback step s i k v

theorem independent (step : Step) (source : Store) :
    Reviver.Independent (world step source) := fun _ _ _ _ _ => rfl

end JsProof.Test262.JSONVisibility
