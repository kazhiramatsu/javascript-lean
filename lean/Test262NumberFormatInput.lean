import Test262NumberFormatRealm

/-!
The expression subset consists of pure literal construction and
variable reads. Function and ordinary object literal arguments can have a
side effect during later conversion. Every Number object is allocated
using the shared NumberData constructor and an actual NewTarget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

inductive Form where
  | simple
  | function
  | array (element : Option Number)
  | throws (stringMethod : Bool)
  | noMethods
  | count
  deriving Repr, Lean.ToExpr

inductive Input where
  | value (d : Datum)
  | proto
  | ctor
  | variableRef (name : String)
  | symbol
  | object (form : Form)
  | box (d : Datum)
  deriving Repr, Lean.ToExpr

def mutableData (v : V) := Descriptor.data v true true true

def Form.descriptor : Form → Object
  | .simple => {prototype := some Brand.ordinary.prototype}
  | .function => ObjectBox.functionObject 0
  | .array v =>
    let start : Object := {prototype := some Brand.array.prototype}
    let base := start.put Assign.lengthKey (Arrays.lengthDesc (if v.isSome then 1 else 0) true)
    match v with
    | none => base
    | some n => base.put (Assign.indexKey 0) (mutableData (.primitive (.number n)))
  | .throws s =>
    let o : Object := {prototype := some Brand.ordinary.prototype}
    o.put (key (if s then "toString" else "valueOf")) (mutableData (.object failId))
  | .noMethods =>
    let o : Object := {prototype := some Brand.ordinary.prototype}
    (o.put (key "valueOf") (mutableData .undef)).put (key "toString") (mutableData .undef)
  | .count =>
    let o : Object := {prototype := some Brand.ordinary.prototype}
    o.put (key "valueOf") (mutableData (.object countId))

def create (h : World) (d : Datum) : Option (ObjectId × World) := do
  let n ← Compound.number d
  ClassBoxed.construct .number h [.primitive (.number n)] Brand.number.ctor

def Created (h : World) (d : Datum) (i : ObjectId) (t : World) :=
  ∃ n, Compound.number d = some n ∧
    ClassBoxed.Constructed .number h [.primitive (.number n)] Brand.number.ctor i t

def eval (h : World) : Input → Option (V × World)
  | .value d => some (.primitive d,h)
  | .proto => some (.object Brand.number.prototype,h)
  | .ctor => some (.object Brand.number.ctor,h)
  | .variableRef x => do return (← ObjectBox.lookup h x,h)
  | .symbol => some (.symbol 12,h)
  | .object form =>
    let (id,t) := h.allocate form.descriptor
    some (.object id,t)
  | .box d => do
    let (id,t) ← create h d
    return (.object id,t)

def Evaluated (h : World) (v : V) (t : World) : Input → Prop
  | .value d => v = .primitive d ∧ t = h
  | .proto => v = .object Brand.number.prototype ∧ t = h
  | .ctor => v = .object Brand.number.ctor ∧ t = h
  | .variableRef x => ObjectBox.lookup h x = some v ∧ t = h
  | .symbol => v = .symbol 12 ∧ t = h
  | .object form => ∃ id, v = .object id ∧ h.allocate form.descriptor = (id,t) ∧
    h.node id = none ∧ t.node id = some form.descriptor
  | .box d => ∃ id, v = .object id ∧ Created h d id t

variable {h t : World} {i : ObjectId} {d : Datum} {v : V} {a : Input}

theorem create_iff : create h d = some (i,t) ↔ Created h d i t := by
  constructor
  · intro ok
    obtain ⟨_,conv,made⟩ := unpack ok
    exact ⟨_,conv,ClassBoxed.construct_iff.mp made⟩
  · rintro ⟨_,conv,made⟩
    exact repack conv (ClassBoxed.construct_iff.mpr made)

theorem Created.wrapper (made : Created h d i t) :
    ∃ n, Compound.number d = some n ∧ ObjectBox.wrapped t i = some (.primitive (.number n)) := by
  obtain ⟨n,conv,_,_,_,inner,_,alloc⟩ := made
  cases inner
  exact ⟨n,conv,(ClassBoxed.boxed alloc).2.1⟩

theorem Created.numeric {s : Text} (made : Created h (.text s) i t) :
    ∃ n, NumericText.Converts s n ∧ ObjectBox.wrapped t i = some (.primitive (.number n)) := by
  obtain ⟨n,text,data⟩ := made.wrapper
  exact ⟨n,(NumericText.toNumber_iff _ _).mp text,data⟩

theorem eval_iff : eval h a = some (v,t) ↔ Evaluated h v t a := by
  cases a with
  | value _ | proto | ctor | symbol =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | variableRef _ =>
    constructor
    · intro ok
      obtain ⟨_,found,done⟩ := unpack ok
      cases done
      exact ⟨found,rfl⟩
    · rintro ⟨found,rfl⟩;exact repack found rfl
  | object form =>
    constructor
    · intro ok
      cases ok
      exact ⟨_,rfl,rfl,h.allocate_fresh form.descriptor,h.node_allocate form.descriptor⟩
    · rintro ⟨id,rfl,eq,_,_⟩
      rw [eval,eq]
  | box _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
      cases done
      exact ⟨_,rfl,create_iff.mp made⟩
    · rintro ⟨_,rfl,made⟩
      exact repack (create_iff.mpr made) rfl
end JsProof.Test262.NumberFormat
