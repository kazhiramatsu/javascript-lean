import ObjectIntlFilterRealm
import ObjectIntlLanguageEntry
import ObjectDefinePropertiesNoCall

/-!
ResolveOptions with coerce-options. A primitive is boxed, an object
keeps its identity, and null throws. DateTimeFormat and NumberFormat
compare two input values, including two independently created symbols.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionBox
open Options (field ascii)
open Filter (Memory State remember record prototypes)
open Values (Text)

inductive Specimen where
  | truth | text | seven | symbol | fortyTwo | foo | plain
  deriving Repr, DecidableEq, Lean.ToExpr

def Specimen.value (sym : SymbolId) : Specimen → Value
  | .truth => .primitive (.flag true)
  | .text => .primitive (.text (ascii "test"))
  | .seven => .primitive (.number (.ofNat 7))
  | .symbol => .symbol sym
  | .fortyTwo => .primitive (.number (.ofNat 42))
  | .foo => .primitive (.text (ascii "foo"))
  | .plain => .object 8

def hint (n : Nat) (t : Text) : Object :=
  {prototype:=some n,properties:=Assign.stringEntries 0 t ++
    [(Assign.lengthKey,.data (.primitive (.number (.ofNat t.length))) false false false)]}

def Specimen.material : Specimen → Object
  | .truth => {prototype:=some 1}
  | .text => hint 2 (ascii "test")
  | .seven | .fortyTwo => {prototype:=some 3}
  | .symbol => {prototype:=some 4}
  | .foo => hint 2 (ascii "foo")
  | .plain => record

def datum (s : String) := Value.primitive (.text (ascii s))
def desc (s : String) := record.put (field "value") (.fresh (datum s))
def attr (s : String) := Descriptor.data (datum s) false false false
def props := (record.put (field "style") (.fresh (.object 5))).put
  (field "numeric") (.fresh (.object 6))
def root := (({} : Object).put (field "style") (attr "short")).put (field "numeric") (attr "auto")
def base : Memory := ⟨[{},record,record,record,record,desc "short",desc "auto",props],{}⟩
def realm (inherited : Bool) := if inherited then base.setNode 0 root else base
def noFunctions (_ : Memory) (_ : ObjectId) := false

theorem installs (calls : Calls State) :
    Properties.DefinesMany ⟨calls,noFunctions⟩ base 2 0 7 (.normal (.object 0),realm true) :=
  Properties.NoCall.transfer_many calls rfl

/-- This projection is relative to the consumed option object. No source
compares identities across calls or inspects an internal wrapper slot. -/
def ready (b : Bool) (p : Specimen) (id : SymbolId) : Memory :=
  let h := ((realm b).allocate p.material).2
  match p with
  | .plain => h
  | _ => {h with extra:=remember {} 8 (p.value id)}

def start (b : Bool) (p : Specimen) (id : SymbolId) :=
  match p with
  | .plain => ready b p id
  | _ => realm b

abbrev ops := Filter.ops .plain

structure Received (b : Bool) (p : Specimen) (id : SymbolId) : Prop where
  box : p ≠ .plain → Assign.freshBox prototypes remember (realm b) (p.value id) =
    some (.normal 8,ready b p id)
  stored : p ≠ .plain → (ready b p id).extra.slot = some (8,p.value id)
  material : (ready b p id).node 8 = some p.material
  input : LocaleEntry.prepare ops (start b p id) (p.value id) = some (.normal 8,ready b p id)
  direct : LocaleEntry.prepare ops (ready b p id) (.object 8) = some (.normal 8,ready b p id)

theorem received (b : Bool) (p : Specimen) (id : SymbolId) : Received b p id := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · intro other
    cases p with
    | plain => exact False.elim (other rfl)
    | _ => cases b <;> rfl
  · intro other
    cases p with
    | plain => exact False.elim (other rfl)
    | _ => rfl
  · cases p <;> cases b <;> rfl
  · cases p <;> cases b <;> rfl

theorem null (h : Memory) : LocaleEntry.prepare ops h (.primitive .null) = some (.typeError,h) := rfl

end JsProof.Objects.Intl.OptionBox
