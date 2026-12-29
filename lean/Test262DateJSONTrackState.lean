import Test262DateJSONErrors
import Test262DateFields
import ObjectArguments

/-!
Two independent call sites can write the lexical counters. The getter
case creates a new function when the property is read. The valueOf
and symbol cases have an existing toISOString method returning the
exact same object held by an earlier var declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONTrack
open Objects Objects.Dates DateJSONCall
open Values (Text)
open GeneratorMeta (V key)
open DateHintRealm (fn)

inductive ResultObject where
  | array
  | boolean (b : Bool)
  deriving Lean.ToExpr

inductive Plan where
  | getter
  | ordinary (returned : ResultObject) (poison answer : Text)
  | symbol (returned : ResultObject) (poison fallback : Text) (hundredths : Nat)
  deriving Lean.ToExpr

def booleanProto : Object := {prototype := some 7}
def booleanCtor := fn.put (key "prototype") (.data (.object 22) false false false)
def before := (DateJSONCall.world [booleanProto,booleanCtor]).heap
def empty := Arrays.build (some 8) 0 []

def allocateResult : ResultObject → H
  | .array => (before.allocate empty).2
  | .boolean b =>
    let t := (before.allocate {prototype := some 22}).2
    {t with extra := box.remember t.extra 24 (.primitive (.flag b))}

theorem boolean_result (b : Bool) :
    IntrinsicOwn.Reads before 23 (key "prototype") (.object 22) ∧
    Assign.freshBox (fun _ => some 22) box.remember before (.primitive (.flag b)) =
      some (.normal 24,allocateResult (.boolean b)) ∧
    find 24 (allocateResult (.boolean b)).extra.wrappers = some (.primitive (.flag b)) :=
  ⟨IntrinsicOwn.reads (o := booleanCtor) rfl (Object.own_put _ _ _),rfl,rfl⟩

theorem array_result :
    Arrays.literal (some 8) [] = some empty ∧
    (allocateResult .array).node 24 = some empty := ⟨rfl,rfl⟩

theorem result_fresh (obj : ResultObject) :
    before.node 24 = none ∧ (allocateResult obj).nodes.length = 25 := by
  cases obj <;> exact ⟨rfl,rfl⟩

def getterObject := ({prototype := some 7} : Object).put ToJSON.isoKey
  (.accessor (some 26) none true true)

def plainObject : Object :=
  {prototype := some 7, properties :=
    [(ToJSON.isoKey,.fresh (.object 26)), (Conversion.toStringKey,.fresh (.object 27)),
     (Conversion.valueOfKey,.fresh (.object 28))]}

def addAction (h : H) (a : Action) : H :=
  register (h.allocate fn).2 h.nodes.length a

theorem action_fresh (h : H) (a : Action) :
    h.node h.nodes.length = none ∧ (addAction h a).node h.nodes.length = some fn ∧
    find h.nodes.length (addAction h a).extra.closures = some a :=
  ⟨h.allocate_fresh fn,h.node_allocate fn,found _ _ _⟩

def plain (obj : ResultObject) (poison : Text) (a : Action) : H :=
  let h := ((allocateResult obj).allocate plainObject).2
  let t := addAction h (.yields (.object 24))
  addAction (addAction t (.raise poison)) a

def trackedGetter : Calls State := fun i self args h =>
  if i = 26 then
    let t := push h i self args
    (.normal (.object t.nodes.length),addAction t (.yields .undef))
  else DateJSONCall.getter i self args h

theorem creates_fn (h : H) (self : V) (args : List V) :
    ∃ t, trackedGetter 26 self args h = (.normal (.object h.nodes.length),t) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length = some fn ∧
      find h.nodes.length t.extra.closures = some (.yields .undef) ∧
      t.extra.events = h.extra.events ++ [⟨26,self,args⟩] :=
  ⟨_,rfl,h.allocate_fresh fn,(push h 26 self args).node_allocate fn,found _ _ _,rfl⟩

def trackedRead (h : H) (i : ObjectId) (k : Key) : Option Out := do
  let out ← get trackedGetter h i k (.object i) 4
  guard (!out.2.extra.invalid)
  return out

theorem read_step {h i k out} (ok : trackedRead h i k = some out) :
    Get trackedGetter h i k (.object i) 4 out := by
  unfold trackedRead at ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp ok
  exact get_iff.mpr (got.trans (DescriptorScripts.guard_then.mp rest).2)

def hooks : ToJSON.Ops State := {ops with conv := {ops.conv with get := trackedRead}}

def withHook (obj : ResultObject) (poison fallback : Text) (n : Values.Number) :=
  addAction (plain obj poison (.raise fallback)) (.yields (.primitive (.number n)))

def initial : Plan → Option H
  | .getter => some (DateJSONCall.world [booleanProto,booleanCtor,fn,getterObject,fn]).heap
  | .ordinary obj trap answer =>
    some (plain obj trap (.yields (.primitive (.text answer))))
  | .symbol obj trap fallback n => do
    let x ← DateFields.number (.decimal false n 2)
    let h := withHook obj trap fallback x
    let (.normal true,t) ← set trackedGetter h 25 (.symbol DateHintRealm.symbol) (.object 29)
      (.object 25) 3 | none
    return t

theorem symbol_write {obj trap fallback n h} (ok : initial (.symbol obj trap fallback n) = some h) :
    ∃ x, DateFields.Numbered (.decimal false n 2) x ∧
      Objects.Set trackedGetter (withHook obj trap fallback x) 25
        (.symbol DateHintRealm.symbol) (.object 29) (.object 25) 3 (.normal true,h) := by
  rw [initial] at ok
  obtain ⟨_,number,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp body
  cases tag with
  | normal b =>
    cases b with
    | false => cases rest
    | true => cases rest; exact ⟨_,DateFields.numbered number,set_iff.mpr ran⟩
  | _ => cases rest

end JsProof.Test262.DateJSONTrack
