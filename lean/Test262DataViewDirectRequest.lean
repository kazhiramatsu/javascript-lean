import Test262DataViewDirectSyntax

/-! Build deferred ToIndex plans from evaluated operands. Resolving
a plan does not invoke user code. The two plans are executed in the
order and under the guards of §25.3.2.1. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction
open DataViewRange (State Plan)
open DataViewBytes (Atom World Offset)

def convert (arg : Offset) : Conversion State Nat :=
  fun s => arg.plan.run (Offset.invoke s arg.called)

def offset (h : World) : Option Atom → Option Offset
  | none => some ⟨.result (.ok 0),none⟩
  | some a => Offset.resolve h (.atom a)

def extent (h : World) : Option Atom → Option (Option Offset)
  | none => some none
  | some a => do
    if let .primitive .undef ← a.eval h.scope then return none
    return some (← Offset.resolve h (.atom a))

structure Operands where
  scope : State
  object : Objects.Value
  offset : Offset
  count : Option Offset

def Request.resolve (request : Request) (h : World) : Option Operands := do
  let (base,s) ← request.base.eval h.scope
  let t : World := {h with scope := s}
  return ⟨s,base,← DataViewDirect.offset t request.offset,← extent t request.length⟩

def Operands.input (args : Operands) (construct : Bool) : Input State :=
  ⟨construct,branded args.scope.heap args.object,true,
    convert args.offset,args.count.map convert,State.observe⟩

-- Reserve a fresh identity before the final live check. In this
-- profile the intrinsic prototype read and allocation have no
-- user-visible effect before slots are committed.
def fresh : Allocate State := fun s => (.ok ⟨s.heap.next,prototype⟩,s)

def Operands.execute (args : Operands) (construct : Bool) :=
  Construction.run (args.input construct) fresh args.scope

theorem omitted (h : World) :
    offset h none = some ⟨.result (.ok 0),none⟩ ∧ extent h none = some none := ⟨rfl,rfl⟩

theorem undefined {h : World} {a : Atom} (got : a.eval h.scope = some (.primitive .undef)) :
    extent h (some a) = some none := by rw [extent,got];rfl

theorem symbol (h : World) :
    offset h (some .symbol) = some ⟨.result (.error .typeError),none⟩ ∧
    extent h (some .symbol) = some (some ⟨.result (.error .typeError),none⟩) := ⟨rfl,rfl⟩

theorem poison (s : State) (id : ObjectId) (key : DataViewRange.Hook) :
    convert ⟨.poison id key,none⟩ s =
      (.error (.thrown (.object s.heap.next)),s.poison id key) := rfl

theorem missing (args : Operands) : args.execute false = (.error .missingTarget,args.scope) :=
  before_prototype (.absent rfl) _

theorem unbranded {args : Operands} (bad : branded args.scope.heap args.object = none) :
    args.execute true = (.error .brand,args.scope) :=
  before_prototype (.unbranded rfl bad) _

variable {id : ObjectId}

theorem conversion_failure {args : Operands}
    (valid : branded args.scope.heap args.object = some id)
    (bad : convert args.offset args.scope = (.error reason,t)) :
    args.execute true = (.error (.offset reason),t) :=
  before_prototype (.abrupt rfl valid bad) _

theorem detached_before_length {args : Operands}
    (valid : branded args.scope.heap args.object = some id)
    (index : convert args.offset args.scope = (.ok start,t))
    (gone : t.observe id = .detached) :
    args.execute true = (.error .detachedBefore,t) :=
  before_prototype (.detached rfl valid index gone) _

theorem excessive_before_length {args : Operands}
    (valid : branded args.scope.heap args.object = some id)
    (index : convert args.offset args.scope = (.ok start,t))
    (live : t.observe id = .live n) (bad : n < start) :
    args.execute true = (.error .initialOffset,t) :=
  before_prototype (.excess rfl valid index live bad) _

theorem length_failure {args : Operands}
    (valid : branded args.scope.heap args.object = some id)
    (index : convert args.offset args.scope = (.ok start,t))
    (live : t.observe id = .live n) (fits : start ≤ n)
    (explicit : args.count = some a) (bad : convert a t = (.error e,u)) :
    args.execute true = (.error (.length e),u) := by
  apply before_prototype
  apply Begins.checked rfl valid index live fits
  apply Extent.abrupt _ bad
  rw [Operands.input];dsimp only;rw [explicit];rfl

theorem installed_length {args : Operands}
    (valid : branded args.scope.heap args.object = some id)
    (index : convert args.offset args.scope = (.ok start,t))
    (live : t.observe id = .live n) (fits : start ≤ n) (implicitArg : args.count = none) :
    args.execute true = (.ok ⟨⟨t.heap.next,prototype⟩,⟨id,start,some (n - start)⟩⟩,t) := by
  let p : Candidate := ⟨⟨id,start,some (n-start)⟩,n,false⟩
  have early : Begins (args.input true) args.scope (.ok p,t) := by
    apply Begins.checked rfl valid index live fits
    apply Extent.omitted
    rw [Operands.input];dsimp only;rw [implicitArg];rfl
  apply constructs_iff.mpr
  apply Constructs.allocated (create := fresh) early (a := ⟨t.heap.next,prototype⟩) rfl
  change Installed p _ (t.observe id) _
  rw [live];exact .ready fits

end JsProof.Test262.DataViewDirect
