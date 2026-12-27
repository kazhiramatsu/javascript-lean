import Test262StringFlagsRealm
import Test262SymbolDescriptorRead

/-! The standard RegExp.prototype flag accessors and their getter
functions. The property path determines the intrinsic independently
of every name, arity or attribute expected by a test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagProperty
open Objects
open RegExpFlags (Flag)
open StringFlags (prototype origin)
open PrimitiveHome (key)
open Values (Text Datum)

inductive Site where
  | flags
  | flag (f : Flag)
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.spelling : Site → String
  | .flags => "flags"
  | .flag f => f.spelling

def Site.key (s : Site) := PrimitiveHome.key s.spelling

def Site.fn : Site → ObjectId
  | .flags => StringFlags.accessor
  | .flag f => StringFlags.reading f

def Site.label (s : Site) : Text :=
  Assignments.ascii "get " ++ Assignments.ascii s.spelling

def Site.descriptor (s : Site) := Descriptor.accessor (some s.fn) none false true

def Site.function (s : Site) := StringScripts.proto 36
  [(PrimitiveHome.key "length",.data (.primitive (.number .posZero)) false false true),
   (PrimitiveHome.key "name",.data (.primitive (.text s.label)) false false true)]

def Site.initial (s : Site) : Heap Unit :=
  let h : Heap Unit := ⟨StringFlags.initial.heap.nodes ++ [StringScripts.proto 0],()⟩
  h.setNode s.fn s.function

theorem nodes (s : Site) :
    s.initial.node prototype = some origin ∧ origin.own s.key = some s.descriptor ∧
    s.initial.node s.fn = some s.function := by
  cases s with
  | flags => exact ⟨rfl,rfl,rfl⟩
  | flag f => cases f <;> exact ⟨rfl,rfl,rfl⟩

def Site.record (s : Site) := IntrinsicOwn.materialize 0 s.descriptor
def Site.result (s : Site) := (s.initial.allocate s.record).2
def Site.recordId (s : Site) := (s.initial.allocate s.record).1

theorem query (s : Site) :
    IntrinsicOwn.getOwnDescriptor s.initial prototype 0 s.key =
      some (.normal (.object s.recordId),s.result) ∧
    IntrinsicOwn.Fresh s.initial s.result 0 s.recordId s.descriptor := by
  refine ⟨?_,IntrinsicOwn.created _ _ _⟩
  rw [IntrinsicOwn.getOwnDescriptor,(nodes s).1]
  change some (IntrinsicOwn.fromDescriptor s.initial 0 (origin.own s.key)) = _
  rw [(nodes s).2.1]
  rfl

theorem getter (s : Site) :
    IntrinsicOwn.Reads s.result s.recordId IntrinsicOwn.Part.getter.key (.object s.fn) :=
  (query s).2.read (f:=.getter) rfl

theorem function (s : Site) : s.result.node s.fn = some s.function :=
  (query s).2.preserves (nodes s).2.2

theorem holder (s : Site) : s.result.node prototype = some origin :=
  (query s).2.preserves (nodes s).1

theorem hidden (s : Site) : ¬ Properties.Enumerates s.result prototype s.key := by
  intro path
  cases path with
  | own node hit yes =>
    cases Option.some.inj ((holder s).symm.trans node)
    cases Option.some.inj ((nodes s).2.1.symm.trans hit)
    cases yes
  | parent node missing =>
    cases Option.some.inj ((holder s).symm.trans node)
    rw [(nodes s).2.1] at missing
    cases missing

def Deleted (s : Site) :=
  ∃ after final, Properties.delete s.result prototype s.key = some (.normal true,after) ∧
    after.node prototype = some final ∧ final.own s.key = none

theorem deleted (s : Site) : Deleted s := by
  obtain ⟨erase,node,absent⟩ :=
    Properties.delete_present (holder s) (nodes s).2.1 rfl
  exact ⟨_,_,erase,node,absent⟩

inductive Meta where
  | name
  | length
  deriving Repr, Lean.ToExpr

def Meta.key : Meta → Key
  | .name => PrimitiveHome.key "name"
  | .length => PrimitiveHome.key "length"

def Meta.value (s : Site) : Meta → Datum
  | .name => .text s.label
  | .length => .number .posZero

def Meta.trial : Meta → Objects.Value
  | .name => .primitive (.text (Assignments.ascii "unlikelyValue"))
  | .length => .primitive (.number (.ofNat 1))

theorem distinct (s : Site) (k : Meta) : Objects.Value.primitive (k.value s) ≠ k.trial := by
  cases k with
  | name =>
    intro eq
    have head := congrArg List.head? (Datum.text.inj (Objects.Value.primitive.inj eq))
    cases head
  | length =>
    change Objects.Value.primitive (.number .posZero) ≠ Meta.length.trial
    decide

theorem data (s : Site) (k : Meta) :
    s.function.own k.key = some (.data (.primitive (k.value s)) false false true) := by
  cases k <;> rfl

theorem probed (s : Site) (k : Meta) (call : Calls Unit) :
    ∃ after, Properties.Probed call s.result s.fn k.key (.primitive (k.value s)) k.trial false after :=
  Properties.probed call (function s) (data s k) (distinct s k)

end JsProof.Test262.RegexpFlagProperty
