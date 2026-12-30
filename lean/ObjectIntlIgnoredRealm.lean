import ObjectIntlInstance
import ObjectIntlLegacy
import ObjectIntlOptions
import ObjectIdentityCompare

/-!
Six simultaneous service constructors, each with its own prototype.
Only the visible paths through constructor.prototype, Function.prototype.call
and ordinary receiver identity are represented. A private symbol belongs
to the realm and is shared across optional legacy calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Ignored
open Options (field)
open ConstructorRealm (instanceObject)
abbrev Store := Heap Unit

inductive Owner where
  | collator | number | date | plural | relative | list
  deriving Repr, Lean.ToExpr, DecidableEq

def Owner.service : Owner → Service
  | .collator => .collator
  | .number => .number
  | .date => .dateTime
  | .plural => .plural
  | .relative => .relative
  | .list => .list

def Owner.ctor : Owner → ObjectId
  | .collator => 2
  | .number => 4
  | .date => 6
  | .plural => 8
  | .relative => 10
  | .list => 12

def Owner.proto (s : Owner) := s.ctor+1
def Owner.name (s : Owner) := s.service.name

def roster : List Owner := [.collator,.number,.date,.plural,.relative,.list]
def both := [Owner.collator,Owner.number,Owner.date]
def exposed (s : Owner) := Value.object s.ctor
def ns : Object :=
  {prototype:=some 0, properties:=roster.map fun s => (field s.name,.data (exposed s) true false true)}
def parent : Object := {prototype:=some 0,properties:=[(field "call",.data (.object 14) true false true)]}
def fn (s : Owner) : Object :=
  {prototype:=some 1,properties:=[(ConstructorRealm.protoKey,.data (.object s.proto) false false false)]}
def proto (s : Owner) : Object :=
  {prototype:=some 0,properties:=[(field "constructor",.data (exposed s) true false true)]}

def home : Store := ⟨[{},parent,
  fn .collator,proto .collator,fn .number,proto .number,fn .date,proto .date,fn .plural,proto .plural,
  fn .relative,proto .relative,fn .list,proto .list,{prototype:=some 1},ns],()⟩
def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def ops (h : Store) : ConstructorRealm.Ops Unit :=
  ⟨calls,fun _ => some ⟨0,1⟩,h.nodes.length⟩

def membership (s : Owner) : HasInstance.Ops Unit where
  callable _ i := decide (i = s.ctor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get calls h i ConstructorRealm.protoKey (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def chainOps (s : Owner) (symbol : SymbolId) : Legacy.Ops Unit where
  ctor := s.ctor
  ordinary := membership s
  legacy := symbol
  lookup h i k := Objects.get calls h i k (.object i) h.nodes.length

def legacy : Owner → Bool
  | .date | .number => true
  | _ => false

def allocate (h : Store) (s : Owner) := (h.allocate (instanceObject s.proto)).2
def first (s : Owner) := allocate home s
def second (s t : Owner) := allocate (first s) t

def active (useNew : Bool) (s : Owner) := if useNew then some s.ctor else none
def returnObject (s : Owner) (enabled : Bool) (symbol : SymbolId) (target : Option ObjectId)
    (self : Value) (id : ObjectId) (h : Store) :=
  if legacy s then Legacy.chain (chainOps s symbol) enabled target self id h
  else some (.normal (.object id),h)

def invokeAt (s : Owner) (enabled : Bool) (symbol : SymbolId)
    (useNew : Bool) (self : Value) (h : Store) :=
  let target := active useNew s
  Intl.invoke s.service s.ctor target self [] h fun id recv _ t =>
    Outcome.after (construct (ops t) (fun _ => s.proto) s.service .omitted id t)
      (returnObject s enabled symbol target recv)

def create (s : Owner) (h : Store) :=
  construct (ops h) (fun _ => s.proto) s.service .omitted s.ctor h

structure Bound (s : Owner) : Prop where
  binding : Get calls home 15 (field s.name) (.object 15) 2 (.normal (exposed s),home)
  constructor : Get calls home s.ctor ConstructorRealm.protoKey (exposed s) 2 (.normal (.object s.proto),home)
  callable : s.service.requiresNew = false ↔ s ∈ both
  created : Created (ops home) (fun _ => s.proto) s.service .omitted s.ctor home 16 (first s)
  value : ∀ useNew enabled sym, (useNew = true ∨ s ∈ both) →
    invokeAt s enabled sym useNew .undef home = some (.normal (.object 16),first s)
  denied : s ∉ both → ∀ enabled sym, invokeAt s enabled sym false .undef home = some (.typeError,home)

theorem bound (s : Owner) : Bound s := by
  refine ⟨get_iff.mpr ?_,get_iff.mpr ?_,?_,Intl.created ?_,?_,?_⟩
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> decide
  · cases s <;> rfl
  · intro useNew enabled sym allow
    cases useNew with
    | true => cases s <;> cases enabled <;> rfl
    | false =>
      have ok : s ∈ both := allow.resolve_left (by intro e;cases e)
      rw [show both = [Owner.collator,.number,.date] from rfl,
        List.mem_cons,List.mem_cons,List.mem_singleton] at ok
      rcases ok with rfl|rfl|rfl <;> cases enabled <;> rfl
  · intro denied enabled sym
    cases s <;> first | rfl | exact False.elim (denied (by decide))

end JsProof.Objects.Intl.Ignored
