import Test262TemporalCoercionPlain

/-!
The helper uses a Symbol distinct from @@toPrimitive and @@toStringTag.
Install the valueOf observer before the options literal. Conversion can
happen later after arbitrary intervening allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}

inductive InputCase where
  | nil | yes | no | symbol | big | empty | observer
  deriving Lean.ToExpr,Repr,DecidableEq

def casesInOrder : List InputCase := [.nil,.yes,.no,.symbol,.big,.empty,.observer]

def label := ascii "roundingIncrement"

def InputCase.number : InputCase → Objects.Completion Number
  | .nil | .no => .normal .posZero
  | .yes => .normal (.ofNat 1)
  | .symbol | .big => .typeError
  | .empty => .normal .nan
  | .observer => .normal (.ofNat 2)

def InputCase.events : InputCase → Log
  | .observer => [.read label,.call label]
  | _ => []

def InputCase.immediate : InputCase → Option V
  | .nil => some (.primitive .null)
  | .yes => some (.primitive (.flag true))
  | .no => some (.primitive (.flag false))
  | .symbol => some (.symbol 2)
  | .big => some (.primitive (.big 2))
  | _ => none

structure Context (r : Realm) (err : TypeErrorInfo) (s : Site) (fn : ObjectId)
    (w : World S) : Prop where
  global : TemporalTypes.Global r err s w
  clean : Pristine r fn w
  root : w.heap.node r.objectProto = some base

theorem Context.more (h : Context r err s fn w) (ext : w.extendsHeap t) :
    Context r err s fn t :=
  ⟨h.global.preserved ext,h.clean.more ext,(ext.2 _ _ h.root).1⟩

open TemporalInvalid.Example (box ctor) in
def realmWorld (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,base,{},ctor s,box s.op.name 5,{},box "constructor" 7,{},
      box "constructor" 9,{},{prototype := some 1},{prototype := some 1},{},{}],()⟩,
      fun _ => none,0⟩

open TemporalInvalid.Example (box ctor distinct) in
theorem witness (s : Site) :
    Context TemporalDurationReject.Example.realm ⟨8,9⟩ s 11 (realmWorld s) := by
  refine ⟨⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩,
    ⟨⟨base,rfl,rfl,?_⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,rfl⟩
  · unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s.op)]
      rfl
  · unfold TemporalInvalid.holder
    cases h : s.op.proto with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _
  · intro f
    cases f <;> rfl

inductive Provided (r : Realm) (w : World S) : InputCase → V → World S → Prop where
  | direct : c.immediate = some x → Provided r w c x w
  | plain : Provided r w .empty (.object w.heap.nodes.length) (w.push (empty r) none)
  | observer {q : Hook} {t : World S} : NumberHook.Installed q w t → q.label = label → q.result = .ofNat 2 →
      q.proto = r.objectProto → q.symbol = 1 → Provided r w .observer (.object q.receiver) t

inductive Numeric (r : Realm) (w : World S) : V → Objects.Completion Number → World S → Log → Prop where
  | normal : Strings.toNumber (ops S (plain S)) w.heap x = some (result,w.heap) →
      Numeric r w x result w []
  | object {q : Hook} {t : World S} : NumberHook.Ready q w → q.label = label → q.proto = r.objectProto → q.symbol = 1 →
      NumberHook.Observed q w [] t log →
      Strings.toNumber (ops Log (NumberHook.ops q w.heap.nodes.length)) (NumberHook.listen w [])
        (.object q.receiver) = some (.normal q.result,NumberHook.listen t log) →
      Numeric r w (.object q.receiver) (.normal q.result) t log

variable {c : InputCase} {x : V}

theorem provide (h : Context r err s fn w) (c : InputCase) :
    ∃ x t, Provided r w c x t ∧ w.extendsHeap t := by
  cases c
  case empty => exact ⟨_,_,.plain,(World.push_state w (empty r) none).2.2.2⟩
  case observer =>
    have root : NumberHook.Base w r.objectProto 1 := ⟨base,h.root,rfl,rfl⟩
    have config := NumberHook.installed root label (.ofNat 2)
    exact ⟨_,_,.observer config rfl rfl rfl rfl,config.kept⟩
  all_goals exact ⟨_,_,.direct rfl,World.unchanged _⟩

theorem convert (h : Context r err s fn w) (start : Provided r w c x u)
    (later : u.extendsHeap v) :
    ∃ t, Numeric r v x c.number t c.events ∧ v.extendsHeap t := by
  cases start with
  | direct eq =>
    cases c <;> cases eq <;> exact ⟨_,.normal rfl,World.unchanged _⟩
  | plain =>
    obtain ⟨_,node,_,wu⟩ := World.push_state w (empty r) none
    exact ⟨_,.normal (fallback (h.more (World.append wu later)).root (later.2 _ _ node).1),
      World.unchanged _⟩
  | @observer q _ made name result proto sym =>
    have ready := made.read.preserved later
    have observed := NumberHook.observed ready []
    have logEq : [] ++ NumberHook.events q = InputCase.observer.events := by
      rw [NumberHook.events,name]
      rfl
    rw [logEq] at observed
    change ∃ t, Numeric r v _ (.normal (.ofNat 2)) t _ ∧ _
    rw [← result]
    refine ⟨_,.object ready name proto sym observed ?_,(World.push_state v {} none).2.2.2⟩
    have conversion : Objects.Conversion.Exotic.Converts (NumberHook.ops q v.heap.nodes.length)
        1 (NumberHook.listen v []) (some .number) (.object q.receiver)
        (.normal (.primitive (.number q.result)),NumberHook.listen (v.push {} none) InputCase.observer.events) := by
      rw [← sym]
      exact observed
    exact Strings.coerce_iff.mpr (.value conversion rfl)

end JsProof.Test262.TemporalCoercion
