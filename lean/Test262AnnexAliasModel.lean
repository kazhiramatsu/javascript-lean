import ObjectAccess
import ObjectIdentityCompare
import Test262AnnexMethods
import Test262Methods
import Test262Source

/-! ECMA-262 (2025) Annex B.2.2.15–16 and B.2.3.3. The optional web
bindings initially reference the original function objects. Sharing is
specified independently of the two method tables and of the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.AnnexAlias
open Objects
open JsProof.Test262.Properties

inductive Original where
  | start | finish | utc
  deriving Lean.ToExpr

structure Reference where
  fn : Original
  legacy : Bool
  deriving Lean.ToExpr

def Original.root : Original → String
  | .utc => "Date"
  | _ => "String"

def Original.canonical : Original → String
  | .start => "trimStart"
  | .finish => "trimEnd"
  | .utc => "toUTCString"

def Original.aliasName : Original → String
  | .start => "trimLeft"
  | .finish => "trimRight"
  | .utc => "toGMTString"

def Reference.key (r : Reference) :=
  if r.legacy then r.fn.aliasName else r.fn.canonical

def Reference.request (r : Reference) : Statement :=
  ⟨[r.fn.root,"prototype"],r.key,none,true,false,true⟩

def Reference.method (r : Reference) : Method :=
  ⟨r.request.target,r.key,r.fn.canonical,0⟩

def Reference.table (r : Reference) : Table :=
  if r.legacy then AnnexMethods.library r.fn.root else standard r.fn.root

theorem selected (r : Reference) :
    JsProof.Test262.Properties.lookup r.table r.request = some ⟨r.method,.method⟩ := by
  obtain ⟨i,k⟩ := r
  cases i <;> cases k <;> rfl

theorem registered (r : Reference) : r.method ∈ r.table :=
  (lookup_site (selected r)).1

def ascii (s : String) : Key := .string ((bytes s).map Char.toNat)

def Original.constructorId : Original → ObjectId
  | .utc => 2
  | _ => 1

def Original.prototypeId : Original → ObjectId
  | .utc => 4
  | _ => 3

def Original.slot : Original → ObjectId
  | .start => 5
  | .finish => 6
  | .utc => 7

-- A comparison heap can instead give every legacy spelling a distinct
-- object with the same metadata. It is not the Annex B initial state.
def Reference.location (r : Reference) (separate : Bool) : ObjectId :=
  r.fn.slot + if separate && r.legacy then 3 else 0

def installed (separate : Bool) (i : Original) (legacy : Bool) : Key × Descriptor :=
  let r := Reference.mk i legacy
  (ascii r.key,Site.descriptor ⟨r.method,.method⟩ (r.location separate))

def metadata (i : Original) : Objects.Object :=
  let r := Reference.mk i false
  {properties := [(ascii "name",Site.descriptor ⟨r.method,.name⟩ i.slot),
                  (ascii "length",Site.descriptor ⟨r.method,.length⟩ i.slot)]}

-- Projection to own data properties read by the program. Slot 0 models
-- ordinary global lookup. No unrelated inherited members are inspected.
def initial (separate : Bool) : Heap Unit :=
  let entry := installed separate
  ⟨[{properties := [(ascii "String",.data (.object 1) true false true),
                     (ascii "Date",.data (.object 2) true false true)]},
    {properties := [(ascii "prototype",.data (.object 3) false false false)]},
    {properties := [(ascii "prototype",.data (.object 4) false false false)]},
    {properties := [entry .start false,entry .finish false,entry .start true,entry .finish true]},
    {properties := [entry .utc false,entry .utc true]},
    metadata .start,metadata .finish,metadata .utc,
    metadata .start,metadata .finish,metadata .utc],()⟩

end JsProof.Test262.AnnexAlias
